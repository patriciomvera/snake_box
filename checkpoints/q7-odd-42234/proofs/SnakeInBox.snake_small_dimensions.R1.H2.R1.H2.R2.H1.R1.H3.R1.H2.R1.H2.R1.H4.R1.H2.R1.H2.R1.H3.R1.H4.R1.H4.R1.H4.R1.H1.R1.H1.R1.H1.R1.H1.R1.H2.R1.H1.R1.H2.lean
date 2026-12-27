import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2176658 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507192107217) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 1187894) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244527) (lf 122610379350227)) (node (node (lf 1695919) (lf 136904768684216) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 131953475846196) (lf 129205167022243) (lf 129205167022243)) (lf 3615931174303144902723) (lf 1859683)) (node (node (lf 3246879176145877778452) (lf 3260685) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 8855301943827363070096) (lf 16643981408) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 58829979607107) (lf 1908841)) (node (node (lf 2214846487) (lf 12483338298) (lf 2214846487) (lf 2214846487)) (lf 66524816023577) (lf 5704933395) (lf 132507057873069))) (node (node (node (lf 73733) (lf 958547) (lf 73733) (lf 73733)) (node (lf 783718705347707014) (lf 15436226662) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200686117051) (lf 53332555817045)) (node (node (lf 10134659219) (lf 17181671612) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 12482936890) (lf 15906218155) (lf 15906218155)) (lf 13758931139) (lf 15504007331)) (node (node (lf 119309428007061) (lf 3244315) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661834773) (lf 139654620758136) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173263995074) (lf 136905372803303)) (node (node (lf 8191210140627843104918) (lf 15704563818) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 3394597273064513765396) (lf 69826572574827))) (node (node (node (lf 1122313) (lf 15168323762) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 119856968712216) (lf 128104447402149) (lf 128104447402149)) (lf 35738221944865) (lf 69825498701855)) (node (node (lf 46732801187861) (lf 140203773386943) (lf 46732801187861) (lf 46732801187861)) (node (lf 4058562945784431853606) (lf 128655746220096) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 15503909063) (lf 128108474425509)) (node (node (lf 120407194837147) (lf 3342663) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 8707854109071898132676) (lf 9150666052579048063144)) (node (node (lf 11208532131) (lf 1105974) (lf 11208532131) (lf 11208532131)) (lf 855787295844221082) (lf 122610110881991) (lf 132507192090831))) (node (node (node (lf 1417373) (lf 7986667575) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 125355600674856) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728441) (lf 1144036915530088654)) (node (node (lf 47832446984211) (lf 1157564758855909568) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446957) (lf 126458199326806) (lf 62126769446957) (lf 62126769446957)) (lf 14564335813) (lf 4353927054535982596134)) (node (node (lf 4093911069) (lf 3195259) (lf 4093911069) (lf 4093911069)) (lf 31339772813337) (lf 14966972615) (lf 1062978719843958954)) (node (node (lf 55528357437477) (lf 15436144742) (lf 55528357437477) (lf 55528357437477)) (lf 12953559227) (lf 66526426882073) (lf 8855513644349823500462)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419347177) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 12886089792) (lf 30239321546787) (lf 30239321546787)) (lf 35738356211743) (lf 121510733439131)) (node (node (lf 270353) (lf 8523833435) (lf 270353) (lf 270353)) (node (lf 1053944578930204834) (lf 12885426230) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235326147) (lf 6778806307)) (node (node (lf 88520954929301) (lf 3211535) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 131956697071716) (lf 3557187619) (lf 3557187619)) (lf 120410416455883) (lf 66528037642343)) (node (node (lf 6375596055) (lf 1089620) (lf 6375596055) (lf 6375596055)) (lf 136902151184565) (lf 6107586627) (lf 15906726093))) (node (node (node (lf 1122437) (lf 974931) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 16107315312) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 14832853197)) (node (node (lf 10403111059) (lf 2089087) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 125356808634426) (lf 12684992677) (lf 12684992677)) (lf 1026932878448541828) (lf 1876069)) (node (node (lf 7969822186296669536392) (lf 3178789) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4279896855820162596884) (lf 7315497029) (lf 136904835915945)) (node (node (lf 53330676293657) (lf 16644087928) (lf 53330676293657) (lf 53330676293657)) (lf 4501284809600976371738) (lf 4280059004650550493204) (lf 62129856897071))) (node (node (node (lf 6198790635083801870468) (lf 7852564565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 128653061865496) (lf 128105521160359) (lf 128105521160359)) (lf 292768064398032928) (lf 69825364451359)) (node (node (lf 99516339626131) (lf 1153061708313116862) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 14362001492) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 130307766132933)) (node (node (lf 102815008776339) (lf 3260753) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 7449747535) (lf 131407546245323)) (node (node (lf 11476983971) (lf 12886007872) (lf 11476983971) (lf 11476983971)) (lf 1548349) (lf 122609976533143) (lf 132507192058031))) (node (node (node (lf 253969) (lf 545000433883349048) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 136350717116456) (lf 58827831877675) (lf 58827831877675)) (lf 141300197630113) (lf 1144036915261587614)) (node (node (lf 87421443301523) (lf 3219847) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849709) (lf 139652339056726) (lf 132503030849709) (lf 132503030849709)) (lf 15637979273) (lf 128108608643239)) (node (node (lf 10805813403) (lf 1187845) (lf 10805813403) (lf 10805813403)) (lf 66524816023607) (lf 1712209) (lf 62129722712141)) (node (node (lf 95119098552483) (lf 16107233392) (lf 95119098552483) (lf 95119098552483)) (lf 12685107373) (lf 66526963769369) (lf 1974385)))) (node (node (node (node (lf 1204359) (lf 9445818464107210014896) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 14362484822) (lf 30239724199971) (lf 30239724199971)) (lf 69823216705591) (lf 122610245001371)) (node (node (lf 1319057) (lf 8255135803) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 786486) (lf 4094009387) (lf 4094009387)) (lf 14161633475) (lf 7181459523)) (node (node (lf 119307817394327) (lf 3326223) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691405331) (lf 131956831289446) (lf 3691405331) (lf 3691405331)) (lf 129207314784459) (lf 62129454227497)) (node (node (lf 12819112095) (lf 14630821978) (lf 12819112095) (lf 12819112095)) (lf 106115288604825) (lf 14430134419) (lf 132507057823917))) (node (node (node (lf 73735) (lf 1007667) (lf 73735) (lf 73735)) (node (lf 2066251531580122365960) (lf 17046839422) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 9371810785588751483038) (lf 53332690034775)) (node (node (lf 14161240211) (lf 572024230805094462) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 136351925076026) (lf 1433647) (lf 1433647)) (lf 56630687948871) (lf 4280131071041755430980)) (node (node (lf 50029725442067) (lf 3309887) (lf 50029725442067) (lf 50029725442067)) (lf 101716973740197) (lf 14832738507) (lf 132506789388457)) (node (node (lf 106113677893785) (lf 1187975) (lf 106113677893785) (lf 106113677893785)) (lf 103916399648939) (lf 52232641372183) (lf 61030076833839))) (node (node (node (lf 630829) (lf 8121147495) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 98967321215016) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421857) (lf 105785658228184424664121374)) (node (node (lf 810733704834072708) (lf 17249067201) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226791) (lf 15435874388) (lf 12819226791) (lf 12819226791)) (lf 15637995717) (lf 1062977070778040516)) (node (node (lf 837756402579759250) (lf 3211625) (lf 837756402579759250) (lf 837756402579759250)) (lf 2287648496959042666518) (lf 7449862223) (lf 130307900137643)) (node (node (lf 15235113123) (lf 14362402902) (lf 15235113123) (lf 15235113123)) (lf 33539064504365) (lf 999917878962077846) (lf 131407411994831))) (node (node (node (lf 1302673) (lf 544999333566283832) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 105565196386356) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595480224) (lf 53332689952801)) (node (node (lf 711652314142883974) (lf 3178761) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751766697) (lf 128657491050586) (lf 106114751766697) (lf 106114751766697)) (lf 972891882010476680) (lf 127008828350631)) (node (node (lf 10805813397) (lf 10201636888) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 14027448525) (lf 62129722662989)) (node (node (lf 125905692565667) (lf 17046757502) (lf 125905692565667) (lf 125905692565667)) (lf 12953559221) (lf 16711884953) (lf 508967238281003088)))) (node (node (node (node (lf 1597587) (lf 9445818463007429755056) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 1187936) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672799) (lf 999920078253801626)) (node (node (lf 1543675923) (lf 17248788669) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 16107044918) (lf 7315365933) (lf 7315365933)) (lf 46734412128323) (lf 15369789635)) (node (node (lf 101715631349909) (lf 3227927) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550824099) (lf 136355146301546) (lf 12550824099) (lf 12550824099)) (lf 129207314768067) (lf 132506789404901)) (node (node (lf 14966579355) (lf 15301910628) (lf 14966579355) (lf 14966579355)) (lf 864792845361676440) (lf 48933972369429) (lf 15906676909))) (node (node (node (lf 1122439) (lf 4501537042519412064306) (lf 1122439) (lf 1122439)) (node (lf 3837174995301750308872) (lf 102264782405656) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738356260897) (lf 53332690001999)) (node (node (lf 46730922074131) (lf 4686022498755334094910) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 119859653066816) (lf 7449468971) (lf 7449468971)) (lf 14430036163) (lf 4280131069392286416932)) (node (node (lf 10404224882845128286226) (lf 3342661) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447589) (lf 15906513101) (lf 16712081641)) (node (node (lf 864779649611399312) (lf 11275395112) (lf 864779649611399312) (lf 864779649611399312)) (lf 105015911276699) (lf 4353854988144777674774) (lf 69826438291503))) (node (node (node (lf 1679505) (lf 8523800663) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 11274977320) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691323553) (lf 140202699612367)) (node (node (lf 47830433718291) (lf 17249018097) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 17046683732) (lf 1450033) (lf 1450033)) (lf 14027382921) (lf 1062977070777794724)) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (lf 4353710855362368028694) (lf 16040730831) (lf 129207851638955)) (node (node (lf 55528088969251) (lf 1106016) (lf 55528088969251) (lf 55528088969251)) (lf 11658630518499585654812) (lf 66526426882133) (lf 140203773452495))) (node (node (node (lf 1433735) (lf 136904835801273) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 12080382004) (lf 129205167038635) (lf 129205167038635)) (lf 4765294659) (lf 436900847076180000)) (node (node (lf 1253401) (lf 3326217) (lf 1253401) (lf 1253401)) (node (lf 7084346957107568115856) (lf 15301640288) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044953874766004360) (lf 8781695141208057757862)) (node (node (lf 14832345237) (lf 12080685108) (lf 14832345237) (lf 14832345237)) (lf 66524279119913) (lf 1728595) (lf 13429734148748914294828)) (node (node (lf 125906229469349) (lf 11275477032) (lf 125906229469349) (lf 125906229469349)) (lf 12685058205) (lf 4501428942933745877066) (lf 508967238012370992))))) (node (node (node (node (node (lf 286739) (lf 132507192107185) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 12482723857) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244511) (lf 122610379350219)) (node (node (lf 927837191354318982) (lf 1153058409375531192) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 136351522422836) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 6913040483)) (node (node (lf 3246879172297385738248) (lf 3293453) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 1466419) (lf 17046683744) (lf 1466419) (lf 1466419)) (lf 12175328513094859710530) (lf 62129454243941)) (node (node (lf 6375612447) (lf 12885426181) (lf 6375612447) (lf 6375612447)) (lf 66524279021593) (lf 6107619411) (lf 15906726117))) (node (node (node (lf 172037) (lf 958515) (lf 172037) (lf 172037)) (node (lf 1035920284480454790) (lf 15704342545) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 140200686117039) (lf 51133398294605)) (node (node (lf 10403094675) (lf 140753327849660) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 117660227125306) (lf 11879686309) (lf 11879686309)) (lf 15369543875) (lf 15772442819)) (node (node (lf 6789122479188201341064) (lf 3277083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 2213861519564692815892) (lf 1679437) (lf 16175145191)) (node (node (lf 1318945) (lf 16107044869) (lf 1318945) (lf 1318945)) (lf 2287666513556575436826) (lf 4280059004650550607892) (lf 62129856929839))) (node (node (node (lf 9739988966106397196292) (lf 8121131109) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101716705222823) (lf 10201333784) (lf 101716705222823) (lf 101716705222823)) (lf 2398355985748246003744) (lf 52232909938767)) (node (node (lf 83417800140907063963435012) (lf 140754603065566) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 131954281152576) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 130307497681093)) (node (node (lf 102814874558611) (lf 3162443) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 1695823) (lf 1925227)) (node (node (lf 11476967587) (lf 12482723847) (lf 11476967587) (lf 11476967587)) (lf 855787295844155546) (lf 122610110881943) (lf 132507192090799))) (node (node (node (lf 1679517) (lf 2039929) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 126455112319016) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 1004422578034032798)) (node (node (lf 47832447049751) (lf 3162371) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446953) (lf 128657222615126) (lf 62126769446953) (lf 62126769446953)) (lf 15638077637) (lf 4353900032388126785574)) (node (node (lf 6241394717) (lf 3219847) (lf 6241394717) (lf 6241394717)) (lf 66524279136309) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 55528894308389) (lf 15704342535) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 66526963769429) (lf 9372026984762365821102)))) (node (node (node (node (lf 1204357) (lf 141303419347153) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 688145) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956087) (lf 121510733373595)) (node (node (lf 401425) (lf 8523833403) (lf 401425) (lf 401425)) (node (lf 1053944579064422562) (lf 688182) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 7181492323)) (node (node (lf 84122774184073) (lf 3244303) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187603) (lf 136354743648356) (lf 3557187603) (lf 3557187603)) (lf 129206509478091) (lf 62129454243881)) (node (node (lf 6375858207) (lf 14362001413) (lf 6375858207) (lf 6375858207)) (lf 101716973658265) (lf 6107586579) (lf 15906726061))) (node (node (node (lf 1220741) (lf 974899) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 16643981329) (lf 26940786663461) (lf 26940786663461)) (lf 864796144299262110) (lf 14832853149)) (node (node (lf 12013723795) (lf 69826975227999) (lf 12013723795) (lf 12013723795)) (node (lf 15906218149) (lf 126456320278586) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 59930430971973)) (node (node (lf 7969822190145161576584) (lf 3211559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4279914870218672078868) (lf 7315628109) (lf 15638257833)) (node (node (lf 87045020344130017658339344) (lf 17046683653) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105016045559987) (lf 1761367) (lf 69826572574799))) (node (node (node (lf 237585) (lf 7852564533) (lf 237585) (lf 237585)) (node (lf 101716705222821) (lf 131951596797976) (lf 101716705222821) (lf 101716705222821)) (lf 292766964886405152) (lf 69825364418639)) (node (node (lf 99516339658901) (lf 140203706269886) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 14630469716) (lf 11745452199) (lf 11745452199)) (lf 8486466157489704943750) (lf 130307766132901)) (node (node (lf 120407194820755) (lf 3162463) (lf 120407194820755) (lf 120407194820755)) (lf 34638441930775) (lf 5302214727) (lf 131407546245291)) (node (node (lf 12013854883) (lf 688135) (lf 12013854883) (lf 12013854883)) (lf 35738222026805) (lf 999917878962176198) (lf 140203907735759))) (node (node (node (lf 385041) (lf 545000433883217976) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 139649252048936) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 53332690051161)) (node (node (lf 118207768879251) (lf 3227907) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783081) (lf 14630518874) (lf 106114751783081) (lf 106114751783081)) (lf 15638143185) (lf 131407277777095)) (node (node (lf 10537361557) (lf 1089553) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 62128917192783) (lf 62129722712109)) (node (node (lf 99517145063587) (lf 16643981319) (lf 99517145063587) (lf 99517145063587)) (lf 12685107357) (lf 16711885015) (lf 62129856946225)))) (node (node (node (node (lf 1335431) (lf 8892402629997261095088) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 14630469649) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705583) (lf 120410684874907)) (node (node (lf 1450129) (lf 13946306040904549089338) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 15301640246) (lf 7315234859) (lf 7315234859)) (lf 15235375299) (lf 7181459491)) (node (node (lf 101715094462601) (lf 3178773) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550840499) (lf 136354877866086) (lf 12550840499) (lf 12550840499)) (lf 120410416439491) (lf 66527500738601)) (node (node (lf 14966595743) (lf 786437) (lf 14966595743) (lf 14966595743)) (lf 136902151184553) (lf 14698569923) (lf 16175177933))) (node (node (node (lf 188423) (lf 811091) (lf 188423) (lf 188423)) (node (lf 3837174995301750325284) (lf 92369177608216) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1144019871287591070) (lf 53332690034767)) (node (node (lf 7748434236364146507923) (lf 572024230804963390) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 139650460008506) (lf 3288719399) (lf 3288719399)) (lf 12027664488512300269574) (lf 4280131071041755430948)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (lf 103915996995749) (lf 15906480331) (lf 16712016101)) (node (node (lf 725166411895472272) (lf 10200743943) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399648923) (lf 4353854988144777773126) (lf 69826438324303))) (node (node (node (lf 9887797121271134814212) (lf 8121147479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222793) (lf 11274731560) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744829) (lf 122610245099727)) (node (node (lf 810733705035423876) (lf 141304358969585) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16040452263) (lf 15704342612) (lf 16040452263) (lf 16040452263)) (lf 13356277897) (lf 1062977070778040484)) (node (node (lf 981871590655615122) (lf 3178861) (lf 981871590655615122) (lf 981871590655615122)) (lf 4353710855362368127014) (lf 14027448523) (lf 131407411962059)) (node (node (lf 8338730055520019054755) (lf 14630469639) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504349) (lf 999917328870719638) (lf 131407411994799))) (node (node (node (lf 1433745) (lf 141303956185305) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 12080283700) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933327044768) (lf 53332287299617)) (node (node (lf 963853893275631750) (lf 3211529) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132503030833321) (lf 131956025983066) (lf 132503030833321) (lf 132503030833321)) (lf 1044949476048404616) (lf 131407143297191)) (node (node (lf 12684894365) (lf 11274616837) (lf 12684894365) (lf 12684894365)) (lf 35737953542169) (lf 16174948559) (lf 62129722662957)) (node (node (lf 125906229436579) (lf 10200743953) (lf 125906229436579) (lf 125906229436579)) (lf 12953559213) (lf 136354006220952) (lf 508967238281003056)))) (node (node (node (node (lf 1597603) (lf 974965) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 15301640209) (lf 127004935774371) (lf 127004935774371)) (lf 96114251522628260181950494) (lf 990912328639266970)) (node (node (lf 1812111379) (lf 15906611389) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 16643981366) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 15369789603)) (node (node (lf 119307817394325) (lf 3277079) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824083) (lf 139653681234026) (lf 12550824083) (lf 12550824083)) (lf 981897982156300482) (lf 136904835916005)) (node (node (lf 12819095703) (lf 15435874309) (lf 12819095703) (lf 12819095703)) (lf 1116998273120764072) (lf 48933972254741) (lf 8855504637150434525356))) (node (node (node (lf 1237127) (lf 1859795) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 105563317338136) (lf 97318121824421) (lf 97318121824421)) (lf 35738356228129) (lf 69825498701911)) (node (node (lf 46732801122323) (lf 141304358887647) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 12885688384) (lf 4228243495) (lf 4228243495)) (lf 15503777987) (lf 4280131071041755185188)) (node (node (lf 10404368998033204142098) (lf 3162439) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447573) (lf 14832738501) (lf 136905372803241)) (node (node (lf 1335331) (lf 12080021511) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 4353854987594686316566) (lf 110621361574202983892762670))) (node (node (node (lf 1286277) (lf 8523800631) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 117659019165736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744817) (lf 140202699612319)) (node (node (lf 30238650343447) (lf 17249018049) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688749) (lf 119861129461846) (lf 62125695688749) (lf 62125695688749)) (lf 15638143175) (lf 1892455)) (node (node (lf 2214830107) (lf 3342703) (lf 2214830107) (lf 2214830107)) (lf 1515577) (lf 13893198023) (lf 1071986469458690250)) (node (node (lf 29140078338083) (lf 15301640199) (lf 29140078338083) (lf 29140078338083)) (lf 106115557187765) (lf 48934106603545) (lf 140203773452463))) (node (node (node (lf 1695879) (lf 140754200363224) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 125356405981236) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 436900847076114464)) (node (node (lf 18143619768341) (lf 3178765) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855234388183685070992) (lf 15435874400) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1663051) (lf 1044962122311188646)) (node (node (lf 14832607389) (lf 442373) (lf 14832607389) (lf 14832607389)) (lf 66524279119897) (lf 5839167571) (lf 132507057873125)) (node (node (lf 125906229502117) (lf 12080021521) (lf 125906229502117) (lf 125906229502117)) (lf 7084401006900703232156) (lf 4501428942933745877018) (lf 508966138500743216))))) (node (node (node (node (node (lf 548883) (lf 141303419363561) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 12483436602) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823350956091) (lf 122610379350171)) (node (node (lf 1187857) (lf 1153058409375531192) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 139650057355316) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 7181475939)) (node (node (lf 3246879176145877778440) (lf 3326221) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 3691421747) (lf 126459138850916) (lf 3691421747) (lf 3691421747)) (lf 12175328519692063703115) (lf 66527500755045)) (node (node (lf 6375596059) (lf 12885991488) (lf 6375596059) (lf 6375596059)) (lf 106115288703145) (lf 5839151171) (lf 130307900350669))) (node (node (node (lf 303109) (lf 1007735) (lf 303109) (lf 303109)) (node (lf 1035923583082487942) (lf 15704662122) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 140200686117023) (lf 53332555767885)) (node (node (lf 12013707411) (lf 15839494332) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 119859250413626) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 15772442787)) (node (node (lf 7969714099905612644488) (lf 3178785) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4279914871868140961828) (lf 5436448837) (lf 132506789404841)) (node (node (lf 53330676293663) (lf 16107217008) (lf 53330676293663) (lf 53330676293663)) (lf 4501284810151336230954) (lf 4280040988602572242964) (lf 69826572574823))) (node (node (node (lf 9740061023700435124228) (lf 8121131093) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318121824393) (lf 125354526933016) (lf 97318121824393) (lf 97318121824393)) (lf 292768064666533936) (lf 69825364451415)) (node (node (lf 86321931657363) (lf 140754603065534) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 136352327729216) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 130307497681061)) (node (node (lf 120407060603027) (lf 3260747) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 5436465223) (lf 61030211084387)) (node (node (lf 12013838499) (lf 12483354682) (lf 12013838499) (lf 12013838499)) (lf 846779546229620890) (lf 122609976631447) (lf 140203907735783))) (node (node (node (lf 1679533) (lf 66527500640313) (lf 1679533) (lf 1679533)) (node (lf 58827026571307) (lf 128654135607336) (lf 58827026571307) (lf 58827026571307)) (lf 141300197728417) (lf 1144036915530088606)) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318524526761) (lf 131955757547606) (lf 97318524526761) (lf 97318524526761)) (lf 14027366537) (lf 4353927054535982366758)) (node (node (lf 4093878293) (lf 1089543) (lf 4093878293) (lf 4093878293)) (lf 35737953558569) (lf 16040845519) (lf 1941613)) (node (node (lf 55528894341157) (lf 15704580202) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 53332287332377) (lf 9372026984762097385646)))) (node (node (node (node (lf 1335429) (lf 141303419314353) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 1187924) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956079) (lf 122610245066955)) (node (node (lf 663569) (lf 8255266907) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 14362001462) (lf 1417261) (lf 1417261)) (lf 14161600707) (lf 6913024067)) (node (node (lf 101715094462613) (lf 3260687) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959873587) (lf 139653278580836) (lf 3959873587) (lf 3959873587)) (lf 120410282221763) (lf 66527500754985)) (node (node (lf 10805829787) (lf 14362386518) (lf 10805829787) (lf 10805829787)) (lf 136901614280873) (lf 14698602707) (lf 16175177957))) (node (node (node (lf 1351813) (lf 1007715) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 16644186232) (lf 22542605918217) (lf 22542605918217)) (lf 1144019871287689390) (lf 121510666272924)) (node (node (lf 14161207443) (lf 69826438225983) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 128655343566906) (lf 15906349229) (lf 15906349229)) (lf 56630151012419) (lf 57731139018789)) (node (node (lf 7969822190145161560200) (lf 3162411) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4279914871868140847124) (lf 14027432139) (lf 136905372803301)) (node (node (lf 106113677910173) (lf 17046741118) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559979) (lf 48934106488855) (lf 69826572574767))) (node (node (node (lf 368657) (lf 7852433461) (lf 368657) (lf 368657)) (node (lf 128104984289445) (lf 136349643374616) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421881) (lf 69825364418591)) (node (node (lf 702645114753925252) (lf 17249067257) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226795) (lf 786516) (lf 12819226795) (lf 12819226795)) (lf 14027382981) (lf 128108474179749)) (node (node (lf 120409073901723) (lf 3318163) (lf 120409073901723) (lf 120409073901723)) (lf 31339772698647) (lf 6375989319) (lf 130307900334283)) (node (node (lf 15235080355) (lf 1106004) (lf 15235080355) (lf 15235080355)) (lf 35738222026797) (lf 999917878962176150) (lf 140203907735727))) (node (node (node (lf 647185) (lf 4464643554372395663416) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 12080037940) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 53332690051153)) (node (node (lf 118208171548823) (lf 3326211) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849705) (lf 125358956118106) (lf 132503030849705) (lf 132503030849705)) (lf 14564335753) (lf 131407277777063)) (node (node (lf 12684861595) (lf 1187973) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 62128917192781) (lf 59930565189709)) (node (node (lf 125905424130211) (lf 16644104312) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 14564384921) (lf 62129856913489)))) (node (node (node (node (lf 1597575) (lf 9445818464107209818288) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 14630920282) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705567) (lf 999920078253867210)) (node (node (lf 1712273) (lf 17248919773) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 15435874358) (lf 3288703013) (lf 3288703013)) (lf 8338874188302428700867) (lf 15504023779)) (node (node (lf 119309428007063) (lf 3162391) (lf 119309428007063) (lf 119309428007063)) (node (lf 12148170915) (lf 139653412798566) (lf 12148170915) (lf 12148170915)) (lf 129206509461699) (lf 66528037642281)) (node (node (lf 10671579287) (lf 1089632) (lf 10671579287) (lf 10671579287)) (lf 136902151184537) (lf 14698569875) (lf 16175177901))) (node (node (node (lf 319495) (lf 811059) (lf 319495) (lf 319495)) (node (lf 3837138962656239321096) (lf 98966247473176) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 1144019321196232862) (lf 69825498701915)) (node (node (lf 1220629) (lf 572024230268092478) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 12885590080) (lf 4228259887) (lf 4228259887)) (lf 12027736546106338197510) (lf 3984965149814424109092)) (node (node (lf 50031738740763) (lf 3178821) (lf 50031738740763) (lf 50031738740763)) (lf 103915996995733) (lf 14027432133) (lf 136904835899561)) (node (node (lf 864779649745649808) (lf 10201653272) (lf 864779649745649808) (lf 864779649745649808)) (lf 103916399583387) (lf 4353854988144777773078) (lf 69826438324271))) (node (node (node (lf 1286289) (lf 8121147447) (lf 1286289) (lf 1286289)) (node (lf 128105521160329) (lf 102265856147496) (lf 128105521160329) (lf 128105521160329)) (lf 106115691389105) (lf 140202699612375)) (node (node (lf 1237015) (lf 141304358969537) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 16107044948) (lf 16040583343) (lf 16040583343)) (lf 14564335815) (lf 1044961022799544484)) (node (node (lf 981886983952629915) (lf 3309933) (lf 981886983952629915) (lf 981886983952629915)) (lf 4353710855362368126998) (lf 14027448519) (lf 131407411962027)) (node (node (lf 1351717) (lf 14630838362) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 1777753) (lf 140203773485263))) (node (node (node (lf 1695889) (lf 141303956185273) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 117659824472116) (lf 102815948431523) (lf 102815948431523)) (lf 9445602263833815416992) (lf 436900847076180048)) (node (node (lf 963857191877664902) (lf 3227913) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132504104607917) (lf 136354072559706) (lf 132504104607917) (lf 132504104607917)) (lf 1044953874094915720) (lf 1071984270166999238)) (node (node (lf 14832378013) (lf 11275378728) (lf 14832378013) (lf 14832378013)) (lf 66524816023605) (lf 16174948557) (lf 13429734148749316948012)) (node (node (lf 99517413531813) (lf 10201735192) (lf 99517413531813) (lf 99517413531813)) (lf 12953559197) (lf 1794139) (lf 4169459615997977296944)))) (node (node (node (node (lf 873787397950718084) (lf 1007733) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 15302008932) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 999919527894007962)) (node (node (lf 1812127763) (lf 17181802716) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 17046683702) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 15772475619)) (node (node (lf 101715094446217) (lf 3162395) (lf 101715094446217) (lf 101715094446217)) (node (lf 837768498751226002) (lf 136355548954736) (lf 837768498751226002) (lf 837768498751226002)) (lf 1053955576194228418) (lf 15638257893)) (node (node (lf 14966579351) (lf 15436128358) (lf 14966579351) (lf 14966579351)) (lf 1116998273120764056) (lf 51132995510293) (lf 1957999))) (node (node (node (lf 1368199) (lf 1859763) (lf 1368199) (lf 1368199)) (node (lf 101716168335525) (lf 10201235480) (lf 101716168335525) (lf 101716168335525)) (lf 35738356162593) (lf 53332690001951)) (node (node (lf 46731190542357) (lf 141304358887615) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 125357211287616) (lf 7449468967) (lf 7449468967)) (lf 14430101703) (lf 130307766132963)) (node (node (lf 10404369013426501156891) (lf 3211591) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101716973625493) (lf 15906480325) (lf 16175145129)) (node (node (lf 2885984291) (lf 12080701492) (lf 2885984291) (lf 2885984291)) (lf 102816351084699) (lf 122610110882003) (lf 132507192090855))) (node (node (node (lf 1417349) (lf 7986798679) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 119858042454056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744801) (lf 140202699579599)) (node (node (lf 47832447000599) (lf 17248952513) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446959) (lf 14362083414) (lf 62126769446959) (lf 62126769446959)) (lf 14564253833) (lf 57731273252903)) (node (node (lf 1946378261) (lf 3252619) (lf 1946378261) (lf 1946378261)) (lf 35737953558581) (lf 14966972619) (lf 1071986469458690218)) (node (node (lf 55528894275619) (lf 15301927012) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187757) (lf 66526963769431) (lf 9372026984762366017742))) (node (node (node (lf 1433759) (lf 140754200363192) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 126455917625396) (lf 129204361715875) (lf 129204361715875)) (lf 6644359235) (lf 436900846807679008)) (node (node (lf 48930482233367) (lf 3195149) (lf 48930482233367) (lf 48930482233367)) (node (lf 8855301943827497320592) (lf 15704342624) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979623499) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 1089590) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 6107603027) (lf 16175177963)) (node (node (lf 6641602578041397330052) (lf 12080783412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1564735) (lf 4501419935184131276826) (lf 132507192107241))))) (node (node (node (node (node (lf 548899) (lf 141303419363537) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 12885426193) (lf 1368103) (lf 1368103)) (lf 35738356211759) (lf 121510733439179)) (node (node (lf 139273) (lf 8523833451) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 12482723894) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14161584323) (lf 6778806339)) (node (node (lf 3246879176145877762056) (lf 3162383) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 3959857203) (lf 128658162139236) (lf 3959857203) (lf 3959857203)) (lf 113813212455107) (lf 57731273498665)) (node (node (lf 4228112407) (lf 688133) (lf 4228112407) (lf 4228112407)) (lf 106115288703129) (lf 5839151123) (lf 130307900350637))) (node (node (node (lf 565253) (lf 974947) (lf 565253) (lf 565253)) (node (lf 1035923583015338118) (lf 16107044881) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 140200551866543) (lf 53332555767837)) (node (node (lf 14161191059) (lf 140753327849660) (lf 14161191059) (lf 14161191059)) (node (lf 15906250925) (lf 12483035194) (lf 15906250925) (lf 15906250925)) (lf 15369609413) (lf 8634112179769926238370)) (node (node (lf 7969822190145161576596) (lf 3277089) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4279914871868140961812) (lf 6241787981) (lf 16712016103)) (node (node (lf 53330676293661) (lf 16643981317) (lf 53330676293661) (lf 53330676293661)) (lf 4501284810151336230938) (lf 4280059003001081724948) (lf 62129856897103))) (node (node (node (lf 11342651529) (lf 8121131061) (lf 11342651529) (lf 11342651529)) (node (lf 101716168335497) (lf 126454038577176) (lf 101716168335497) (lf 101716168335497)) (lf 292768064666533920) (lf 69825364451407)) (node (node (lf 99516071190675) (lf 140754602934462) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 139650862661696) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 125909316706469)) (node (node (lf 120409073885339) (lf 3211601) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 6376005711) (lf 131407546245347)) (node (node (lf 15235063971) (lf 12885426183) (lf 15235063971) (lf 15235063971)) (lf 855786745484361882) (lf 118211661586583) (lf 132507192058063))) (node (node (node (lf 918828892453732484) (lf 545000433883349080) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58826892337187) (lf 131952670539816) (lf 58826892337187) (lf 58826892337187)) (lf 141300197695665) (lf 1144036915530023070)) (node (node (lf 84023517438318590189256710) (lf 3195139) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 136353804124246) (lf 106114751783085) (lf 106114751783085)) (lf 15638143173) (lf 128108608643271)) (node (node (lf 6241624093) (lf 1106053) (lf 6241624093) (lf 6241624093)) (lf 35737953558553) (lf 8781650092566125297862) (lf 62129722712165)) (node (node (lf 88255274378863047984037892) (lf 16107044871) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12685107381) (lf 66526426865689) (lf 9372022478413690945710)))) (node (node (node (node (lf 1597573) (lf 9445818464107210014928) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 14362001425) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956063) (lf 122610245066907)) (node (node (lf 1187977) (lf 8255266875) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 14630469686) (lf 3020251173) (lf 3020251173)) (lf 15235342531) (lf 6913024035)) (node (node (lf 119307280507029) (lf 3293455) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691405347) (lf 128658296356966) (lf 3691405347) (lf 3691405347)) (lf 129206375243971) (lf 66528037642341)) (node (node (lf 10805829783) (lf 14630469637) (lf 10805829783) (lf 10805829783)) (lf 136901614280857) (lf 14430134467) (lf 132507057823949))) (node (node (node (lf 1613957) (lf 1007699) (lf 1613957) (lf 1613957)) (node (lf 57727649128487) (lf 17046683665) (lf 57727649128487) (lf 57727649128487)) (lf 1144019871287689374) (lf 1826911)) (node (node (lf 12013756563) (lf 572024230805094494) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 131953878499386) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687883331) (lf 59930162274341)) (node (node (lf 1269787) (lf 3309885) (lf 1269787) (lf 1269787)) (lf 103916265447603) (lf 13758980293) (lf 16175145189)) (node (node (lf 106113677910169) (lf 1187847) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559963) (lf 47834326425623) (lf 69826438324327))) (node (node (node (lf 630801) (lf 8523817079) (lf 630801) (lf 630801)) (node (lf 101716168319113) (lf 139648178307096) (lf 101716168319113) (lf 101716168319113)) (lf 106115691421873) (lf 105784551419033653416149022)) (node (node (lf 810731505810817156) (lf 17249067249) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16040452267) (lf 15301640276) (lf 16040452267) (lf 16040452267)) (lf 14564253893) (lf 130307497435301)) (node (node (lf 120409073868947) (lf 3342687) (lf 120409073868947) (lf 120409073868947)) (lf 65425170161703) (lf 7449731143) (lf 130307900334251)) (node (node (lf 12013887651) (lf 14362001415) (lf 12013887651) (lf 12013887651)) (lf 35738222026781) (lf 972895731106496662) (lf 140203773485287))) (node (node (node (lf 9961593105864873607174) (lf 545000433077911608) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 53332690051105)) (node (node (lf 118208171532435) (lf 3350935) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607919) (lf 126458467762266) (lf 132504104607919) (lf 132504104607919)) (lf 1044953874766020804) (lf 131407143526599)) (node (node (lf 14832345243) (lf 10200743941) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 12396716465226540220432) (lf 59930565189677)) (node (node (lf 99517413499043) (lf 17046683655) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 136903762043033) (lf 62129722499121)))) (node (node (node (node (lf 1335443) (lf 9445818464106941382832) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 786449) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672815) (lf 999920078253867162)) (node (node (lf 1204243) (lf 17248919741) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 15704342582) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 15772459235)) (node (node (lf 88520954912905) (lf 3211543) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170899) (lf 131957099724906) (lf 12148170899) (lf 12148170899)) (lf 129207314800843) (lf 13282196222757368004648)) (node (node (lf 12819095707) (lf 15301640197) (lf 12819095707) (lf 12819095707)) (lf 136901614182553) (lf 981902380672499858) (lf 15906676941))) (node (node (node (lf 581639) (lf 679987) (lf 581639) (lf 581639)) (node (lf 3837174991453258285064) (lf 10200989720) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1581121) (lf 53332690034719)) (node (node (lf 29138736029715) (lf 572022031244836926) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 117660629778496) (lf 7449485359) (lf 7449485359)) (lf 13893165251) (lf 4280113054993776934948)) (node (node (lf 50031738707987) (lf 3195205) (lf 50031738707987) (lf 50031738707987)) (lf 99517816152213) (lf 14832771277) (lf 15638241449)) (node (node (lf 864779649745617040) (lf 11274616839) (lf 864779649745617040) (lf 864779649745617040)) (lf 105015911276715) (lf 4353827965996922093590) (lf 69826438291535))) (node (node (node (lf 1417361) (lf 8523800679) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 105564391079976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744825) (lf 122610245099679)) (node (node (lf 30238247673875) (lf 141304358904001) (lf 30238247673875) (lf 30238247673875)) (node (lf 8781505959783715651750) (lf 16643981396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15638077639) (lf 1062975421309026468)) (node (node (lf 981886983818403986) (lf 3342701) (lf 981886983818403986) (lf 981886983818403986)) (lf 4353683833214512447510) (lf 14966989007) (lf 131407411765419)) (node (node (lf 29139809902627) (lf 786439) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977629) (lf 53332287348821) (lf 140203773485231))) (node (node (node (lf 1302663) (lf 141303956054201) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (lf 1597507) (lf 3579091739248066953248)) (node (node (lf 963857191810515078) (lf 3293449) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132504104607913) (lf 139652607492186) (lf 132504104607913) (lf 132504104607913)) (lf 1044953874766020744) (lf 1071984270166999206)) (node (node (lf 12684861589) (lf 12080021509) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 1080978823360118928) (lf 13429720636300764741676)) (node (node (lf 125905692598437) (lf 11274616849) (lf 125905692598437) (lf 125905692598437)) (lf 12685058221) (lf 52233044189211) (lf 508967238280806448)))) (node (node (node (node (lf 1089541) (lf 958563) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 15435874321) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 1810525)) (node (node (lf 3025491222364862709779) (lf 17181802684) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12684992683) (lf 105565599039546) (lf 12684992683) (lf 12684992683)) (lf 11953940561512599404548) (lf 15504007363)) (node (node (lf 119307280490633) (lf 3195163) (lf 119307280490633) (lf 119307280490633)) (node (lf 1482805) (lf 139654083887216) (lf 1482805) (lf 1482805)) (lf 1053962173398221003) (lf 128108608659625)) (node (node (lf 14966841503) (lf 15704342533) (lf 14966841503) (lf 14966841503)) (lf 1116998273120665752) (lf 4280059004650550607940) (lf 62129856929895))) (node (node (node (lf 1630343) (lf 1728691) (lf 1630343) (lf 1630343)) (node (lf 92919941079177) (lf 117657945423896) (lf 92919941079177) (lf 92919941079177)) (lf 35738222010417) (lf 69825498701903)) (node (node (lf 46732801155093) (lf 141304358756543) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 126456722931776) (lf 7449600047) (lf 7449600047)) (lf 15503843527) (lf 128108474425541)) (node (node (lf 102815008792731) (lf 3227975) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 15906611405) (lf 16712016041)) (node (node (lf 3615787041520735256611) (lf 442375) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 855787295844221098) (lf 119311441748167) (lf 140203907735787))) (node (node (node (lf 1679493) (lf 7986798647) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 11275075624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171377) (lf 140202699579551)) (node (node (lf 30238650327059) (lf 141303956250817) (lf 30238650327059) (lf 30238650327059)) (node (lf 62125695672361) (lf 125358687682646) (lf 62125695672361) (lf 62125695672361)) (lf 15637995657) (lf 4353927054535982596166)) (node (node (lf 2214830101) (lf 3187075) (lf 2214830101) (lf 2214830101)) (lf 31339772813353) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 29140078370853) (lf 15435874311) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187741) (lf 53332287348761) (lf 9372026984762366017710))) (node (node (node (lf 1695903) (lf 140754200232120) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 128654940913716) (lf 129205167055019) (lf 129205167055019)) (lf 6644392003) (lf 436899747296051232)) (node (node (lf 18143619751945) (lf 3244301) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497287824) (lf 16107044960) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 58829979639883) (lf 1071983720075411622)) (node (node (lf 1302559) (lf 12482723845) (lf 1302559) (lf 1302559)) (lf 66524816023593) (lf 5704933443) (lf 132507057873101)) (node (node (lf 8412490009117514285188) (lf 442385) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244535) (lf 4501428942383386017818) (lf 141303419363565))))))
set_option maxRecDepth 524288 in
private def p2176658 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bac4448b03103a1d6c44f869d11a2233c4668afb15762bfc5808a9106d22d6a484c9d91432142c5d38ba10c3a2bac4448b03103a1d2c48487bf0f9e10a457f8afb07820c4c44f8a9114f223444668abb16020d745ad4bc78b3e17542e58b2897872f0c452874b11952f0e1db8bc1914a1d3c4204ba1974e142c140827917422bac4448b0317862f145e08bc7117e22825e3c50b04f20a045d08aeb174e22245818bc3178a1d6c3be8aff0f062be441283c1118a0c4c46888cd152229e455d8b0106ba2d5a5e2c74b1176227a5e1c83d0e9e227c45f83c097831d6c44a88c517630edc4204ba1943227644ca861b174218ac0334bad8cb619640414ba7975a2c0c28583ad07620f241408279143226541f583e107ce2ee40338abb14f22ec45db8aff177a2bec5d388cd10821d544624bbd8d3a21025dbc8cf0f7e23125d3cba716012ec653c882513b2265441d8b5f1762227429d8acd177a2edc5dfcb4d16012ede5db8a78977b0d745484bbb8dae1b4439a81fc976f20c440e8325064e075405f86d714862be42f881e310fe0e5c52f4bb1932a27645af8bb0971b00240f28b8c975b142c1da828104f228644ec899511122bac1f58067174318a430d8b9b8b2a164c00e450b943226545cd8ba1107620f41e2850b175a2c0c4448aeb07d60fa430d8bb58c52019a5d6c50b17362e8441e83c5078e28644ec8995085224245dc875e8a172e6c5d0883d078a0f1c50c89d9132a2e8c5818429084e020c2858bb497432e6c50c89d9132a2e845818bb712121d8c5dd83c507860c6418d8bad00392eee4ec8a1917422c0c5db89090eba26545dc4bb797422c0c5cd8a1913b2265421483c3078e0c6418d801d176e1d845dcc3eb16f92ede50c89950a1e2ed61f583e900cd2e865cd8a1913b226544448aeb174214645d183c5174b0c6418d801c97470fac5d14ba18ec22df41f5862b078a20fc30d4b9b943227644ca8ba502da2e6c0a6814f17222ecc4848b0317462df45d04bb38eba1d8c156853300cd2e6e5d2816d143226545be8b9a974b28644ec8995174a053c054831b0162050c0a48aeb077e2224581842708422df40418abb1742156c2ae85d3113e2ec656e8bab919a2d4a5d2ca1913b226545c88ba5028e2ecc00e8319077e2eac5be875c974b2ec4580899513b22e444128aeb11122c0c5d2801d06320efc5d584210eba2a4455d877d0f060da45da4ba5974a054c0b78bb1160226544ec8b91176e0efc5d58bad0ec52ede4128313114a2a4453c877d0f060d8c5dacaff16ae2be25d2caeb11122c0c5d88b01132a27645c88825103a286409f842916fa0efc3ae83130f7e1f3c5488a7915fe2bec1b18ba4976326544ec8bb106320ee400e8bb315d62ebc444819917522c0a5d9ca19132a051c5be8b94976326544ec8b9114320efc0cb8bab0eba1d8c2998bad003a2ebc0a3851700ce020c15582d103a52ebe5758153111205bc58188cd11412eb650c89d90a32145457580831112109c5814bab832e28644ec899505aa020c3ea855f16062e844448aeb028e2df25cdcaeb11122c0c5d08a1913b226541d7816d07c20fa41f38abb00ce29e428785310a162e6c0a48199003a1a943ae87bf0f9e2bfc57d8ba716022ea646688c6974f209440e8375174b1c244344b9b95d6222458188251432276404187d70eba1a5c44e8af9119e233457f8b9b16012e8e50c899511122bac1f4851100cd2e8650c89d9132a1d843af86a30d4a00740a7814915d6222458189098fae1f5404148fd921223a602988e911f92e7e3cf86e0973b20941f083e7157629e45cdc37516ad2e6647280bb172f238c0044b958d4614643b04b938ec62e4635186a500392e3e0048b8d80a6238c4af88fa971723344614b87910e2c0c4128147143226545c3853300ce1e643ca8af915fe228454888d1119a2aec5808b8986d22d5a5c3c8871606185432a8add11422e1646888cd17072aec5a9cb5316012e065a98adc96ff17544334b7d8f161e240334b7b8a2e196430a4b7986260f6c1e04b7796022ca45bac70910cd2dce42d841111612dc626085ca96df217436f4b6d896e144c24a4b6b868229e25b4c06f11ce258c4844b67921201ba5b2c36910d12d8e186883896c31224242875a90e32154433886b0e120da4561486f90e2206c4374b5f8b1e164400e4b5d84361bea5acc8cf15fe21145ad8afb119a234455d8b5316b22b725adc70910a221a25acca9110aa21a443587011696175426085cb11761bd25abc8430e1e21a25a9c5ab10a62d4c5a64b55908a21aa5a9c36915212d46023825c969f07ac1a24b4d969221145664b4b8e121c3c57d869515f12d26594886a968f2d1c55f8ac30e12219c4228ab4968f2d1c54c836910de21ac4228b3c968f2d1c1b48a950e12219c4228a8a968f21bc4358709108a2b425a2c1f90da92d0e53e870915012ce659c8b3696770dd45444b3996722cec0fc8b4195122cfe1bf8a52967b2b443848ad496772ce41b6836903f2295a59cc35b06822cde59a8a8906ea29b259ac36306d229c2599cb3116162c4c3818b1c96632cc4582870916112cc6382870f16212cbe56f85dd15f12ca65948b2d96562b242ee8acc9657178c2ec8adc96532b5c57385d716012c9e4338843108a2b3a592c1510016019a591c02b014605ac0a8807100cd) (ReplayFast.packedGroup 6 0x8c1914c198726305e17b825e982b0fcc0334c1391b621fa608c5a5130d303e0128023065130361c6888098170ca44bb4c0990861ada603c6550ba5301634186b6865b213419443238646208c1964c0391a22272600c71b10f52ffe3c1889e97fb12c42d985510dbd2fee25585b297f30e2446f887c97ef130437d4bf5804a008411c493f92ba24fa321c85d0b06190c25885b297e71f1440b4bf187e211d25f7c8d117db0fc444f4beb89821c9c2f586fb1076173a5f4c84710d92f9e182835f06512f9629d806697c71a0c3594be1911a2f7e2be883897a714c45e94bdd8daa1b4c29e879100cd2d662b18b5897b71f6c2b1808297b30a043b14bd7908a219a5dbc21b0e521bea5c3c7c701052e0642788b096b30b540414b5391a6230a5a6c6a10039142e2858afd111a2bac5ac8b4d16a62e1c2858afd111a2bac4438b0316b22d3445088cd160223445c08aba96a7142c57e888716062d4c5ac8b4d1142233458088d1157622345758617170316345c04b4d96a62d345ac850b15fa221c581888d15d628644ec899507d60fa40338bb70c3214245b588ca976f142c57e8b53169a221c58183af11952e1e5c388a4975b09ec1e34b538a162bf44438b03143222345758b4d13b22eb421388c5119a234455d865516a62b725bbc79f15f52d362858afd110e2c0c4ec8a19111a2bac5a68bad0fb62bec3e68aff16b222ec45083eb132a0fa4033889d0f2e2be4381876507ce29e41f08abb07921e745bb8b0115220d745ea8a5f106220b440e83270d622b342ce8bb697ab1c0c4168825173b083c3704b778a162bf44438b03169a223457589d914322eb45ac88bb11420fac4ca83e900ce22743cb8af90f9a2e7457f4b4d96b2142c57e8887160622345758a1913b22d3445e8b6b0abe18641d788a0969b2d642858afd110e2c0c4468aeb104a20745a687d90abe1f2c57d861515fe163446388cd16ed2f4e299889c974320fc1d98616969b142c57e88871606231c4688abb119a2c045d083e714f20dd44678aff16b22234575882517a6185c2c68b4c97a7142c57e83e714f20dd44438b03111a2bac40e8a1913b2053404187db178f2d6c57d4ba18a162bf44468aeb143227645d083bf07820b3c0a6808297432d642858afd111a2bac41f88a5170e185a5acc50b15fa221c581888d15d628644ec89950c5218ac03383e917422dac5e38b59118d2f1e5d68605174f09c41e14b6b8852109c0414b598a162bf45668b6b110e2c0c41f88cd16022a441898a7911a22aec1ae8b5897432dac18d89d9132a0c6400e883f107a142c57e888d15d62b3430f8887160620bc40e86590a2618741dc88cb118e158c4668495092e2f1a5b5c50b15fa2234575862914322654315806707d2221c5818825103a27645b583bf07820a841388609029a1814041889f119a233c5808aff119621043ec856316962bec4338b770baa172a5b5cba10a162bf44468aeb0c5228644ca862b00ce0fa44438b0313b2108421484271576020c5488bad174e0f143048b6a97a31a844204bcf8d3621025e6c7cb170b233c4614b6b87fa22345758629143226543158067159a187c4438b03104a20745c288c30fb21f2c57d8b6b15fd2ebe3b386b096d7209444f879905562be45b58baf16ae2c025b5c35b06ba2daa5d7cbaf041e2edc52f4bc381c603845d54bb7905e207439f887b10fa17542f8838d0b46290c05f8a78975f20c441283529757084c10a8b6996d200225d3c27507762e6c30e4ba18a162bf44468aeb0c5228644ca862b00ce0fa44438b03104a20744ec86070c06182c1e283c104e210842148abb01062a442af88c3170b210446688cf16022bfc5a58b64921302d42d1450b97422c0c2858909174e2e1456e4ba78eae1d6413f8281143227644ca8b5f1746020c2ad85150aba174c00e80ab10812e8e214865f11952e86484850b04fe0a0413c8a1913b226544448ba315d6146428b8511173600740418067029e0c6c3158ba0970b142c484875704fe28644ec8b85084210a455d80830aba2eac4614b858a1624243ab8b8511892e861e0819f0c2d2e0e0a786169213142c13f828104f228644ec8995174e242441d883f16be2e6c575888916062e843ad876516fa1e0c3be8af915fe2e0c1e084290842020c5488abb179a0074053888916061d9456e8bab15f22b74461862f0ac22edc5d78af9105a20744ca8bc30e7e1acc52f81ff03c60d1c53c4bcd95ba20fc41d882d103a12345d588a1118605e43178baf176e2f0c35981d5068e1cfc53c81e314bd2f2e06e83549793083c1a94bc390f6175441788250be2290c5e0c0dd0b692ede38087030dea2bea5d7c825103a2c04594870f06d221b25c1c99513b2142c140890917362bac41d8ba10eb628645be888916062d7c56e8ba7077602c409f88c5175e23445c14ba1932a2764285828112122e6c575888916062d7c56e8ba70e962e1444f49098a1609fc13c8a1913b226544848ba116062224575814d029e051c0418b9116fa019c3ad86290aca18525d0c50b12120ef45d38bc10a1624241de8ba10eaa21025d0c50b143226540b783bb16fa2edc57f8ba704fe209440e89d90eb61a745c8889f11962bec0a488cd010619745bb49099212142c5d38ba10c3a2bac4448b0317862f2444a88c2979324245d38ba10c3a)) (q (ReplayFast.packedGroup 6 0x21ba6c2cd851b0f21545004d859086024c04788670e0209846c1c35b10d53606421871310cd35fe1ff83549afb0c5418b801c9af71c8446c887c9a63025404987650ece34c26bcc9af12d2021405c80bd171d35de3908bf29aeb223c5b14d73919a22726b8c897077d35be4218d6d8d0a1d9c38786b091cf258c4734d6b812a023c3958d69898213ca6b3c1a9089523f647e806e9acb18bc33c4d63895616da6b0c0dd0b6d357e06e83569aa30254049808f00ea01cc4d885eb0e7e096c6a884f29abb0c141aa4d5b910e1ebc6acc40b1701355e0d284090891355605f8c389aa70f2c2234d51844e006c2654d4f90a221b25f9c0950126233c5f94d4d8afa352e310859e9a931cac37a48fb91f6014a6a3c363129d35161b18a009a87204c5144d4186b6310a69fc5d50bd617c45088d3d93ea34ee2bd8d39817e168a69bc37510d534d61c0886a9a670ff41df4b9786f621aa472c8e5172d34c640c8a289a5f1c3c5144d2d817e0c9a61bc58d186d34ae42084911a36181c44e4d29880a22d2693c0bf03c60ddc194494392be250a692c4850a5e12a2691c0ab01e130561fa8c149a4314e429a86d09a3f1f2410f86f69a3b1fa42608b329a372f4c28d4d199186231c2128b5899b7132466d4d178036131c37a86fb0f92088268ac53b0951344e3e488169a232b7c3818ae09a1334143cb87991a11343e4ce89991a1b1a5436a4d0b9a0a1e543c98d09976a019c683c3f51141341644e889f07e62ed2681c58d0c3a18542e980a90c560542680c18f033611c25dac62b176933fe2af8553102d33f621187cd119133ee3e58cf98ae6205a67bc3f1068533d625f86f499e70dfc4374cf1908a310a5c3c7c9170d33be39186f699db0ffc2234ceb911222ca630c1750a7e3182674c2f708d9339e25186d499cb211c1ba8c4299c7222462c4ce183d6337e10c825c99bb222c4594cdb8f8e1bd266cc847129d335e380886899ab1e744574cd38baa21ba668c85510d1333e25586fe999b081c1a94c9788223132622c2a900cd30fe2ea886a98431c4c4344c11881622c2605c71510d11aee4d38c450d760d6c40e8c9718211aee62289a7184225bc61f8831103a009401186bb1982302a65dc38f10f930fe6228831103a00940118c0b134e32ec4398c3e997732ec608c9a7188a20bc40e8027004622042ea8c1099871a7437a4cbb934e3114418881d184225bc0128023071e302a622c9a7188a32ec1ad8c2112de32f62f8887e997731144d38cc3197632f2665c8970da532f61ad8c2112de22042f789931316233446d89ab130632f46264cc58bde2202661c9a7188a0d6c64b8c2112de220435dc5d50bde1aec4c54ca188160d4a639c7bf16a531164d38c4512ee32846394cbf8e662202639cc73134d325e38087330e4e325a639cc4512ee00940118c2912f5316642d8cbe988b30844b7838f198a31646618c45130e260c424899710fa1cd4396871b12e6268c639899a9993102c6264c59998a206c62c8993119a236c4d589830c7632f44594cc7871e2202622cc45130d331666286bb18b13316610896f071e17544408c3f98aa1c9c61f89731336083c4bd4cc38baa33061c7887e997f102c4594c73804a00843858c72997b102c4bd4c59931625ec610896f071e17bc44080d518b230fa65dc98710921ccc4cb4cb983f21cc43694cb7880a22ca65ac79519670fdc44f4c2587f20fdc6124cb18d2e2102657c37b189d3086610897a995b213c4334cab83f21cc434b877b0da532a648a895f1249315e427886a8a93151c2a44c1d870a3072612c79300cd252e4af894a984330944d38c571841329e384886e98430dbc42a8c2110d5329618983db0681328e1b7894f90aa21aa488c94f11df01bc4778910984b309406e897a994321344c34c9f8b06327631885fa993720f43ae4c9987fa22ca64ac14f0c3930964c58c951849325e4cd8c05132d32562f5835b11021cfc4b9836b12f5309662b8c251326261c64a8983188b009c01185a1004a008c30f88a107920fc46224c25984a236c4c14c8990ae322264ac023004206a40834c2598ae008c0108c25020d324e1f388a49923053c1e34c8f8f1e019a646c70d10d1322e1f888a099131edc4574c878f4a22ba642c2e30891320e31d88b699030fc41a04c05804e00946024c7f8f26206263ec79318c131ee3d28c798d061b7a63bc6830dc51aee61e89868d6b1ad440f86ba98eb1cfc43e4c7385c608e2638c65d18df1f644614c6d89821bd2635c2d1010531a6390887a98cf12ac36f4be1909a2f822a4c549115d30fe0128021187d31961c4887e98c718bc4574c618f2a019a62fc7a5116130fe380873f187d317639c887a98b70c341a94c59840e2fac62c491d92be247262cc99b0e7e083c4b94c57932617944c34c558e7e3032629c19f086516a64598551116116862d088210b51314632e8082923f258c48f4c4f908e21aa626c63b10b222ca625c5190c3531261e48322988f0f9c1e04c45864625da621c85310d5310632288b2987f08dc4b94c3d804e008c61c4c3b8e6e1b4a61cc57b0b4930de32985170c3930d63cc806698671ca4618c39310f930be3e288c4985b0e2443e4c2b8bd621ea614c3050651309e31a88b2984b06a44c94c238c5e1732610c845130d307e32b85d2983b0bdc23a4c1b804a) (ReplayFast.packedGroup 6 0x27d4702c1a90cf1380e04a808f1bfe3806247848909e537fe04a808f00ea26c402c896d099612a42794dfd919a1c04381870710fa28a44fc8ddf072e0e3461489f5017e27f26f6ca09141a284450c85d71b1e310a5a6c9b112da1a7c5a64deb902e20643e2878d14421c1450e4d3d941a28446f68a2d0bb2211469e861f1bd627d46b58c429bd717644228091011e37aa6f6c07500e237b446686689bdb37b443f4dfb978228026fcc1e306512f064308bc09bef12ac2784ded9a7a2834508857b0c5e187c50c85d71bda27f46cbcd97071e28045e089f49bdb28342eb8091011e21346f68df5909a37be2eb8d3a9a7b2844506862f0c3e01d40388a190cd2175c6f78a2d119a37d44fe8df7109a34f26f7ca110bae03546f74df793fa03545088091011e01c44d88a0101ee21841828017014202a4055812d06b60e5c1ca89f9141201cc02b835706aa083c1fe840b07fe28845188a05118a0f1c3e782849beb02440478071136237dc6fa8a2d01ea0e3c0964df581aa37d45084df780e226c405080f69beb17646f7c57b1bdd37ce02c80550c0218b26f8ca2d1bdf214c2da4ded93ea37ae6f281249bd302d405f834313f937862ed8de09bcf01c402a80b102a5379605a8d929bc701544b680a701a137864268d3a9a57227403a807300ae378414181cf03a234ac3ad4de180ea01643af875d0c06124c28d4ddf812a024c3df877d1029377617187f29b8f28946e6822b0d0a373c5148dc70d65376e1e483249b9b08ac51286851b99374e39c8a289a6315ec2cf4c29845628943428c291a62373639c8dcc9a63374c4668c29045628943428d309bb31e7436f4c298e02374c1158dd91452234c5f9887d14420d6c38389f9071a280461489fc9bb3175450687011ba61aa402c80570fd21e6c466889d1baf187c6c94dd394322894518888710b218ec6e98a291bab1e844574dd39462216450c863b144a221c04a809311b2335440b4dd18b2a05426e7c6851b9537365148dcb8ece1aca698cd310d65371e46c8d309acb35944fa85f11aca27d46e385ed1421371e6e38a2c9b9311cc2108a051aea28026e3cd6513ea28342bd8849016a048435485d5012a024c04789b100ae25b46e387010e261c146ca89f91442097c0e08203018e007425d84f3092e16926e3c8531b8b1aa45934dc3879222926ddc38d10f9364e2bd85a29ad70dbc5004d659b2603e435485d51aca35ac5168dbb11a2233c5048a2907023706387886e9b771aa407c8d931aca016402b805512da227c3cd80d3019a005c00c80a7062e36ec4204dbf861a36f62bd88389b771a9c3918bf29ad7016402b805512da233444f879b01a6033400b8019014e0c5c4208d770d4d35966c98d651ad6367c4504db9812a023c6da4d9f80b201543164d6b81f201d4038805900aa25b40668019014e028c28e861d0cd235ac6cf4db78c3e168a6dac70109e536ce424857d0b4536ae31085a29acb28c46c986a90baa016402b80551aca36cc3cd862d114935966c980f90d52175403a805900ae01544b68a191ad628b446c88db0f36282445281a90c3e033400c80a7014614746b2861c9ad7210c4318dab01f208ac51286850d661ae43898705092e27e45108d6b0be536ae6c985d5144a1d943b38a291b3228c46d58db391b223745168a091086213c69a4db18a3a18726d7c405184d36ae6c98765113d3666467889e9b2717546c98a2d1b560cfc19d8d951b3136b6467889c9b57364c51683c9016a08ac4fe837b0645366642183f114120e046c3886c9b2b024c04787010e2609844fc4d939b2603e43548a25012a024c02a896d1b2a1d943b38a2911b2206439080d3019a0cd400b8019014e1a9c4204d95943203e46cc8da11b2936a62028c4c9b4321245064d99944a01544b6888f140a0f9c0694d9581f228946ca822b144a1a146cc87010d65366602a896d1b3136763d786de9b33034c19d887c9b2b23644668a2914621e8442c8be18c7622ba115ca250d0a07546c08a2d1b2a36745048be11b3227e40f189fd04560c4c1a280b50bd628442f88da113e908ae34281d51b3227e40f189fd0456368e2f889f4845728244fc8a05045602d42f58a111b430df46d2844381ba2802115c1d50122023c1a2834906060f24500836507fe0d541a980d50456048c2218da313e92f866ce8a091b2a36045168a2506b62f844fe838f140227d46d08a0507fe0c341aa80dd1b2536866c08a2d144a36546ce8a0917c227f41c789f514020d6c0ea83131b42284406e8da5016a369e1f383469b4b17540808da3835228626d0cd811b3f17ac5164be190f221dc1ad81d50d0a024c04781e313f20e5c12d8a0113ea081c182835706a603741fe840b142228c450688c70caa2f8450a4d9d9b0228b46ce8393071227e40f189fc9b3b28940ea86851b0228b46ca8d9913f2078c4fe8ca5140a223c6ce887d11aa28645188d9f11be28a26cfc7a1115e18ec6c94d9d944a07543428d81145a36546cc89f903c627f4049809110e62fc26cdc30d06a93666049808f04ae098410387010e761ca45148b9f144136566c08d951459365e4308a009b2b28044308d938bd628426c8c84310a236426c0c5d51b01364638288669b1f0da45004d8d87fa10446c5c47107c228126c2c7af0dc136060ea8d8513f2361c6c04d898706))) (q (q (ReplayFast.packedGroup 6 0x3b5e72d83c710823b4e3ac861c97e3024c0488bf09c2b286450685e3108a28447698a311c2a28a404980911402315c5f8c35b06d20d8c50489fd11ba2fc276ac6e70dde3892769ce15145203d44678deb1d6628645068a2110a238ba762c019015236c270fc69d18d9385650088551432283470f85d51c2a3b12768c88711613b3e41e896d13623b34458888b110e28145128b91029e187472fc759078d385642288671c2a1c3c72f4ecd8f4a1e84510869d14493b166cf858d1d8a210407a8d9f0b1a174c70f8071136217b46914de781ea379a765c1f904ad3b162608ec49d9301c402a8ec7815e0542762ca0110aa28645068e1514413b0e3cf86de9d83214470a4ebf8032131c07885d29d7b1f3c4614ebb92da26c46be88409d6b0e442354e1f9c3e286475a8a0c9d7301c44d880f11a4602a41e04eb78f3e289275acd871c5d3ace46787c511853ac618e88409d5f0254049879d0f5e20543be8a249d5b0f9c2154eab8e0a210c4344ea990ae22ba6cbc095012601cc03a8e251b2e20626c6cd8d14013a9e04a80930f3a2054710877d14421ebc5124d8d812602446c64ea58e4e21ea751c70310ae31ea750c63519d53a7e3ce88b09d3b1e945c04e1f812a023c38087091c3e13da74dc5830c6217742d94e9991123a2274bc31310813a5603980750d2e1a543f04e938e3a1b42748c31710813a3e3c680950126236439688189d1b22244574e8b909e3a2631a88ae9d0f1a540fc871f0da93a1620288b09d070d9c1aa4e81812602441c48bf09cff005c00d85969b0328943b38d811cfb1a143594e7b8e3e1b4273cc35517860d4a485c90b00dd39de1fe88b89ceb1c643684e738f1a36626f5c09501261c046f54e718b0616d2737c7af115d39b620888b29cd7210c3594e6987fa0d526f3cde7118d399e2c186310b6939966ae89fc9cbf397c5104e5b8032053c6d84de7919a233c44c80f500e601c402b8055119639941df83c11cba054c6f380171cb6210272ec609029e39744204e65945a286418989fd108e28041b18e6390aa2834730c5e310d50ef641f8519172a0ef430e4e5f8d2a287272ec07500e626c44b68b4d17221f8272dc755050939660ea86b29caf175472ac73310f5394e5e089f49ca30ec43b04e4f8e72205a726c1e3046d392e03a80710cd139263f2875a9c8f0c4c1e04e458f3e1a2c36f4e438e7e27e2720c7651c1d38fe18283249c7b083c1194e3b87fa38dc3f94e3987fa38de3ce88c49a6b17a469a4e35944238ce38288689c5338344204e0f9096078c5f14d8f892e13c207ac05900aa03d46c786550c59363e07a8a0d0c5e28c450c8e0f145238a46c74d8b9b162822716c1e30d6d362e0498091116e22bc1fe888b1b1538a67148e2d0e0238bc39c8a2c9c6317bc6604e2f8bc62f5a716c77d012a024c712879d103223745048e2b916e102c5004d8f946238a46c78a249c53216c5004d8f9462221c457879d0f5e28847108d8f1459389604a8093102e22544094e21812a024c46c8721102d363e42285e310ce21ac3808d8f143a1c1451084c11c4228026c7c09501261e3440c88dd1b1e2822707c05900aa18b430280f50b1a286430f8e0f140137564438dd49c47319c2784e19910e22ba707ca31141a18bc70c8e23145a28c44458a05110e2894417881d10b62834048808f136225b42f58e1d14421e9471285e513ea383c2e484b902562e941cb884113f21a5c5ea8a1c9c1f02540478e0e9c4f1d943584e259c3a28842f58095011e3894707ce0f09ed38964d8896d0b9212e45d28841172224240594e239c32207442d85e31c2a388470fc4c11441386642d8e191442387c51688450bc61304710c095011e219c435870106de13dc2f689f49c3f38645108e1d812a023c70dc4c10e4e17ac27b4e1990b6321a70bc5eb1101385642285e316e9384e2f28e049c2302fc1944e0f8e021ccc39f8a1d13f21a0c5ce4e03860a20e26fdc8491be7078c1924df185c611126f6c1e30d69372634188389b2f1df43f34d3d8d3a1d6a19ac8450bce34d207ac07500e219a40388a0d142228642eb8d3d0c5e26c407a8d41145a17cc4228d97062e03dc6218a0101260244047835b06d2048c504833511a211d26cbca2d108a175c4fe8d45188535062f88a0d142228642eb857b1a8103d65068a111432175c2bd862f01ea21144268849145a27f450e88cd1b2e34aa6a0cdfb13e934ae399887c81eb37cc420868100e201d43318605141a284469e857b0c5e187c0498091136225b46f688d11be2288442e8d2b0d321a6c34b801d144a03d42f98dc9022b048408a80b281eb284442e8a0d0af601c44d8805512da35041ca838901ea034c0594d4191a2024c0488dc89a57234469e8093012228747018d41145a373443c8d2a9a8328345088a190bae380c4688d3d0126024443185f31a82377c3a083911a5711cc23a88c10842226c6954d41943a2844048808f1aca38347078d410245383e03889b101ed383600b80190d4d37c64208a0d142228642eb857b177a1a545a68a1d1aca02cc06a8e0d1b9a37c2706ca1d11a228345088a190bae016402b8bf314521e6c44f83f113fa383451688530e1e35144364e0d985221f405f839513e937b65048ded1c1a28b26e6c7011b9938367048a189c17125c2cf4e09941a28442eb8e078be2) (ReplayFast.packedGroup 6 0x5b45d94c8f8f22323a714c0b11c513c4e1b18a8a9e2305e445288a110123c0a49dc95f12753c3e34188570f4a1b82786c7111bb92dce5b988b11e1710145444f099e12216c4308ae89e132a3442c8a9c9e0f2a1c4308aa290a7214c42a8a8c9e0b2c5442c8ae09e07018c030879a9e031854156816d17a6019a77fc695085f12fc37d442d885e01f42164efd94be2bfc5818aa705c610142224efb859e0a1277cc251049e13e277bc06300ca0fea77ac5d71a613aae4288eaa9de70d141a0817701993bc642f8eef8d1620e2776c02f0da93ab61f88eac9dd71a2c3704ee9861a3b9e1ff83529dcb1cec6dd4ee383da1b4a770c8490b3d3b7e1868edd90be2f2276bc85f0dbd3b564698e1898d700f46354e2b8f9a109c4624e2590be20e270cc5eb18b9382639686d89c0f0c1c1828a869bcf21344258ace9b4b14dc44e4b6b81062dac32f88c69b4727b40414d9f8336174a6cbc01900363ac26c5c583107135e630b8619092214726bac6830d0a2c3a6a8c8611ae935060f186b29a7f223c612490792be241a612c30710712eee242851c964726646128a7a888717645eb40f5845a28b450e8b2310a603d450c844314422eec380870f14523acc7128a310f3a1ef431d8e1914492eee1168a2d14322c8c5068b4d90a638ba48dc06f01ca24344ac891a888708b459185ab145a2ca46c88a1c86630c1c192422d941a110c50e8849169a28a41988a21088608b45918d9f143203d430f8a1d0e061a0c506885d00e201544b68059177628c446688c71a8234fc6f386de9a7f12a469280190912164c30e8841077205425ddc57b0bae18ec2d88e0b1bcd16c642e85b2888708b459183310b56025404789b100ea34fa116cb23141a28642eb861f1b1623341168a091d0227f44268d3b1b4508b650c861f164628342eb8e0714322c8c07a8331169a362c466861f141a365c2bd85d7045a167c424884d143a27f43c186970e66227c369833910f908b607a8b230662288450c8b4d1452365c6c588cd00ae25b424b822d0e021c2c381887d13f228746a881ed071a1e0c34b8bba845b125c50c80f516460cc45108a0d169a28a46c588cd1a8217c44fa81a90bae217404a808f088612ac25785b109e61ccc39f8a1d13f21a0c424849d06fa36943708105041608b46bc87730d65110e1988a21164628342bd8a190bae217422185b69b1728c46c588db14120cc45108b4d14521e9450c8b230c7621747154d8b866228845a68a2914621e9450c8b230c7621746c58a3114322c8c31d861f0b563822767c81d115d365e5148a2110ba01cc03a8a250fc21e7c5c58a31110e2f825a6ca0d066228845918e8f11b228744248d971bbe2d346fecdfd1b8d365e46c83310e72365a5a6ca250e722d3275cc30517953976469887a9bef1d946f4c2e30ff5379e04a808f1bed373638186b09a831e743d288c3146134fe39984f909ee128c2654331866203d469f88cd1d7934fe1988d9f0d3a34fc41f896d13622e6c30386091a82281450c8b231462222c64b8a009a830a043b0889b078934fe6cf8dcd14321c9c198869d164616ac07a861f108234fc28c861d1d920ef41dc88951bce350443d4d3f943a2834424896d00b212a46be89fd012a023c69f84f89afb25b44d88d7c9b9b373439383310d3a367c4b689b1141a21343c189fd0da21b4c0f984a317363aea6e6c3310e4e286434e8b230c3e1e0c50686d11acb15ec2eb8e0a86631c9c512833116992fce31d8dd4969b2c8c50c887b119a23645188e6514510cc65918d9f01ea0254047896d00b20cc441d883d169a1a7c34a8a1d1aca2fcc50684a9109230a46e68e5d1daa13ca6e6ca0d0122023c44c8877024637a44fa4bf39b9a2832198cb230b5628645068dcd06622fcc6a0ca310c763502198cb23143228945148331119a28c4732c63b0f42221c42c88ae86632c8c6cf8a0d1b9a01544b689b110fa397450e8e65109a27f41c783310daa1b4c251889b1d7620fc2ca80cd068d39965918d9f141a373472e8a1d10fa25b44d88e651d721b54198c33103e62e6c4204eb9964628342bd85d50c3e382a732c61f141a34fc4fe4e5d90fa28a44248c291cba27f405f8da29cbb0e344fc87111b8d373638d8a1d1092373270ac1a9088d2d3603a8059169a1a747624b239422385451685eb16452f9e4458b72964738545168d9f1422163407a807300e225b44d8807500b217342e58b23119a231c461887f1dba10ac5f3884107723b5c5d24be780e638545168b23119a367c50880f5118e16342e6887f00e2016403a89b111863b7421585cb10f61bac41e87391cba1f843a9861c964728c407a8d9f14223854516858d0b9617345068091011e01cc038805700aa25b44d880591402216c5f38a090866102c732889911b228a475c8b231d9e2102591c0ab1a4604b40688313062a2c8c00e8ed78916187275cca311402216c06a835b06aa2804182830d13fa28141c78eb89ccb280407a8d9f1422163470a8a2d141a17345f38a09081621fc1ad8a0110b6035403889b11dae03c41c78e649daf216c06a807500b202ac0548ed71b3628125f3ca0100e226c403a805911b63a0443f89fd072a0e4c42689f501e2348c4fc80bf1d8a210434b8a1d03c62f9a76ec395089a03c4691889f1d8a1d1c4204edb91aa21fa76cc8df18c9)) (q (ReplayFast.packedGroup 6 0x30cc56b870f159e1a5415a8285043607b437c8d0d097e129c041813f00cd3dfe56a88a315a22cf43818ad7159e3cde1c98f2499371364451870115162734506898908da0e4c1c8838515ae29cc42a884719363d2c7a24c9b88da0d6c238870115a22cf43828811159e3e2c56644d99312273445187011e6e3d2c26c846305e20bac5068c9b1f0d3cde26c82f711462cf479b4f178ea2186a5d2c6d10da6128c0f68ba51e2e007278dc35b06c63c6a26cc3e111b62b5c7c88f7f159a2a2c42a88a30e022734506898909b20e441c28a3d14e63e362f48cae89b33d2c1df83c108d63e3426c8169043a086c409877f1eed3dfe7c888db15ae228c3808a8b15aa1c3c56786951efe0e441c28a3d1f1e29ca7c3c6f7043a3e1a7c4cf8915993dfe46d8ad711462b543878acf1efe3e427c9c1f70da53dfe4c489cd11461c047a583bf141a3dfc5bc8f8d008e087410d826103ee0a127c8c8db15ae228c46e8b3c9f1728344c48c8f03623e2a15ac6951e962ecc14082f105d63dbc1e082b50df21e14121806702d211ba7c7c6f70dea081c2608f5515913d2e41e8f4a9f1b097c0238b79107a1bda26cc2f70ae611ac26c883d07822de40c680470106087412f44d99f0e087437c84d904bd3e2e51e8f898bd221aa15ac69d056a0a047b786f904761b4a7c3c6f70dea3d647b7c4bf09763dba7c2c4a70db13e0e3c2875b0a5e1b427bfc69d11461c044e68a0d13123dfc56b870f159e1e0c45282b50eb61b4429882790946019c5d28f8182de0f027bfc8a30e0227345068989072611ac37b86f5043a12fc25d8083174a06341e04f7d83320f02630c89f18c222823bfc77f0f02019a7bdc7650fe53de613c83be920f241c0374f7785420a1215ec2bf057a0d4a20cc4191eeb19044594f6f81062e947b783c09207014c4a689029ee719147b8c5830b653dbe0a4801c9eab0c1443080dd1ea93db65d2801d078202c44204f6b8c6a37527b4c73511013d9e17582f104861bec41e8c9b8d3a1a847ab48a39516228c1ad839315ae0e4451e8385193629ca473c8e700113d167a284709937211c42a8acd0bd221b215acc9b077d0ace15a82b306a5251e13f83be926f251c4b189369eb71d94798c3e1113d228e54588a310c23cc451e8f5b15ae3c742f0836f10d93d6e7ad8c749e633d6c54588a310c216ac7b18f309ecb1d9c5694f638e7e220e2f888829ec3028c0b580d09ebf070c1014f5d808e048a7adca8b114621842d588db1e613d660e581c9077d3d5e14283be9eab0d841ab4f53808e17c40954f5183aa0c927a7c0dd14793d366ea8ad29e972e9425d86f49e6f236c56b4f3195ae3c747944c518f3a232a451ca8b1592228c568872b18a23c6470b8a7315ae0d8c78e8cd098a326244e68ac911462b44260872b1e722a2c6288f2d15ae3c7442a8f4b159231447968ad7141a27344518ad10e562a2c42a8f1d0982262479882eb1e6d3d263ce87a11e913cc623684731e620f7c0c781b298a326244e68ac911462b44260872b1e722a2c6288e1715ae3c7442a8f4b96fe173a7a4ccc315a53ce641d8b5d16bd314662882eb1592228c568872b09822a2c7a48ad71e3a215479bcf39139a28344c485ed008e03b427b84f5010614d42ab84a90b1e172a628cac911462b443958a8b139a28344c48c5115b2216c7988a3d1c2e3cda7a4c72b1c2d3cc639584c10bda011c130825f09ee070410e8b5f0b9e172c07685570105314656488a315a22a2c4e68a0d1312235456b8f1d10aa3ce439584c10bda011c130825f038208745af8c511176172a451cac91516217c79888a29e8f217c109868f0dc13d1679583c09e5b1cfc2f588829147228c51e8a8b10be3cb479bcad71e3a3cda628cba318a2232a7a1c281077d2de61e08f2b08d52dae25c85ce91472b3c5b58ac90bda011c09581af114617b4023812b1516217c36d89cd08d2119479e8ad71e3a2de439e825f04c2070411382cb10d20d8c5398f4186260efa5bcc9890bda011c094812b02e2119479e8ad7035e2a2c42f89cd141a2b545ab836314e60c4c5bc80c7077e054c65281c3053a2ed400e8067114a12e4250853909e13cf639f888096d72a2c42f8ac916d63cc639b8f1914e6385c56b8f1d1e613c4625186d09147011c2f689cd141a26241f0846d08de0bac17881b10106019c25e857109e2128468a853d11452dae5458f2d15ae3c7442f8f39159e3cb456b8f1d0d062b244e689890bda011c0758b6b15aa0bdc39e826104be07540e0801d097213d424b86b696d72b3c5b58ad915923cb456b80eb0bda3c7454589cd13122e4479e8f11107e2e9479fc4b90b953c461f080eb008e17b40768acf1516217c4e68989077e0f0463d8b5f0b1a0a040e481c302a6097478881b1025931ee2f68c7a9e7b1e9442f8c629723217c4e68989110e22245698acb1722163442083131e652dae5648a8b1e5a2b5c42f89cd141a234446288c70cba2dac16487cd08da2b541ed8a731e770d8c5ab4f39947a3cde1b788689e6b19544654f3394e63cc61b188689e5f16344204f2d9e462b2263dc7a5115e18bc2e584ab18f53cae0c6816903653ca659488669e4f32945394f258e6a21f2791c73f1c2d3c8639f88829e3f160c5654f1d9086211c5678f1b94e63c660fc8ca49e2f050c1e04f15894e1b425d9c3c7077e) (q (ReplayFast.packedGroup 6 0x25264ba8948928b26044a24933932224ca041c96d010524b64b6892c807300a401c49c9805a3d6a4b3c2c31e65012601480488087021c0214045810e0112021c0310085011601880448107259c0414015802a020a009c013010500460088082803b27a400e49c593a200724e0c9cd003926f64e4801c9373270400e49b593b200724d8c9ed0039258e4f8801c92c3279400e495f937a00724aec9b5003925664f0801c929b277400e4949937200724a2c9c5003924ce4ea801c925b26c400e407980f2007203bc077003900fe01f801c807b00f400e40398072007203dc07b003900ee01d801c80a724cc02940099266002247cc93311f101be4a6806e91ef253447b490192b22402476c95911d924664ac8948922b25644a248eb92ba23aa487c95d123123d64ae88f49127258c449490d92be24b2482c95f1229224e4b0889280df243c0374901921a01ba029c90500a523fe47f805291db2404029400991da0022475c8eb00112f663528bd89cf3217c73c4f6d90be1b9268bc0151a2d2ff642e8bfc978700cc5e14bab806a2eaa630c09118c138a60578e289d8b16547624d819086360275fc0151d7d396e2ca8e5a9a3300fc68c4d0b91ba342a0f3c02503cd106642d84189ecf1a5c7c14b238f1a2c8a694c88b1a51325e4458c969ec7213c4344f61872e3d8a787c7031e1d3d4e1cb8f52988f0c4c6234deb8e0e383a68fc8cf1bd533f646b8cfc99cb1a8468f4bdb8bba33925dbc03f17b5039e01980e6835702240d540e58066039210bc035042d12ce01b84b2896b00dc25a449f804e127a2b7c6a1176d010e0108042818702342b7404580420112011c02301853d7e3998e169eb70a747af4f4b91b63cc27a4c38919493cce0498f329e330e1478c4e8191b63a026efc8cf1bbd34560178d149a4700ec69144cb807e132a2bbc0950aed033e01580ce819b00ac06640d18056034217dc09305f50be604982f885ff024c17f430181260c020dbc091036d012601c8048837302440dc41b3812206ca5acc03f16b103c601d80f081e700ec0794225807a0892110c03d044103de01d80f681a700ac06942fd81260bf2102c02d040906d604881b4844700f41114227807a089a254c02f0951080e016820283ff00b40ff4201805a08020fec02d03f93cae0488f2a9e7300ac7b04bbb8a5e2eea692c02f1a4924a61ac8355040e20dc6b186fc91c707ac0fa828483cf1a0c346868f0012079c471895f12513cce14d82fc9e4f17543188583178217c451e4cf983520dcc2234b87808e04aa5a4c5170c29228e3878866856b216c1fe88b08487090c4e68a0d083a107c04182b51692228c17b8b870e4a33e2451c8a315992e6e26486fe91472b545a482431516108456c885b139a283420e841f0106228c1fe89cd141a26244588ed111122b4c565869d0fa22e6a78ec1f500cd228e42d89cd141a26243ce87a115a61a745cd8acb1112228a5cdc5170eb61d8c5ec8b7d07762e6c315861a9df731f444f4b49959a090c545842115b2216c5a4835b07260e441c28efb15ad3c6e3be889e96932d2417b82b5141a262477fc3e118c211d264dc1b108e9228e1fe89cd131231344598ac90c6a228a63dc5650aae205a5d2c8110ab220625a4cb4915992d7e4238b5a96932d7c56b8b3d16920d6c1c88a3d172717a44374b4995a22b545af8ad7167a0ad478e8b49159e1a0c7ad86b316b607547898f2696933c74121842115b22a2c78d8b4896bf0ad41c98c74856b23745668ad504860ad4545842115b22734506841d083e020c1fe8b5e9723145c34e87d10eb52de65e08a3c96bf216c25f872b1e9222dc768863b15a62b2434e87d118d90ad612184571516108456c88db15ae3c7415a8acf1e3623745a4c85b167a21a215ac8dd0569228e5658517186e0eec0a78b92856b0ad456a46f98ba62b2215acad10486108456c88db15ae1c1422b8f1d1516216c7998ad111b62b5c382824308ae3c742298a8b08422b6442d89cd13120c4c652834303d62d6c6c8836f165228f45af80c7172231ea121c3e1131228344e688a30e020ad45d286f916f22d2464d8c3315ae0bdc56a870f159e090c1758eff17fe1f8a64dc2eb0fb2020c4638f6703323dbc18c83c096930ad45d286f908e2228c3808c3315162de41ad838514e62d2464d8ad496932b5c42389cd141a26245c38d0103262d242608f390ba5326e37c8a0d11461c045d28c3315ae0ad44e689890e1e326c5674b79974a1be4237846d114630cc56b82f715aa1c3c5678a0d1312227c4508d090f2e05d431646f987c2237437c4b4995ae21545a446f991b62b5c4518ad50e1e2b3c5d28695056a1c044e68a0d13123d2c5bc82eb11a21be43c187e30d2a3dfc77f8d0d0436128c7b64f7f8d2a07b411d8f6f0df53d2e5668a8b11b62b5c4518ad50e1e2b3c78d885507220e1477dca3d14e617a46274b798d2a11ac37c87830f2e1e6403381b102d22de41e183191df53d16023812c974b0f847c88a8b15a2217c4518ba515ae2cf438282f7159e11b478d8391070a28f453988471f11326e23683911e8a20f4236839108e23cac7a283c306320b3c37c874b1eed2e961c9846d05ee3dfa37cc6d10da62e9425381f700cd136632288ae856b0f8426c88a30e022734506898919360bdc17582f115aa3dfc7a583c1077e) (ReplayFast.packedGroup 6 0x32a652e8b2f9fee2bd235dc57b0c421aec534867917b62cbc65785b50bf60d8c65446bb9fee1aea793ca5f16023fdc53c402387fa008c7938acf15f2175c56f4f278baa309452c8acd159229cc2ef8a3d10fe0e5477f8ab4984b17546128a5b15ba179443f887b147e0e543938a8d156e27b45704c258baa175c52f8a79060e21fc43d835b0e4e2a445e48afa8047008c5678af914f62b7c6128aec8013127c0048938984b15ec18385b31072188433a89db132e11f42a285a30b3e02ec29290268047008c52c8acd15962b2453985831dfe2ad45458bc1147a0e54793887e92771a0c3428ad10f9e2b4a011c3fd0046296c56d8a7515ba15f418389138c42168c05f8a3f0be221fc43d835b0e4e2a345e48ae080470ff42bd8023131e274c5098a5d14ee078c18380fb971603ec35c859f0936309454740fb8d061a1457787cf15e1008e811903317161e74310857b0b6616d433a86790a8a26ec4bb85a30b3e026407d815f093628d401185f1122621ec49d88e514da1c047a384b4a067218c35d50238af629e45c58307200e20e280aca91184b0d7c1a9820918491ae630f889d11421d941e486b90b3a0caa803c6830d0a401a5a6cfef204640ac80a88b31699408e7f78ab31fe622ca80acfef205640544598ad8a02b40ac7f7901511662ba280ad02b202a22cc57b5015a02a22cc5865015a02a175c52f902314f1405680a88b31509405643188b30d762c0a7fecffd118e3fbc80a8ab315462a8455385d710b22a942be8ff30c42280c4e185b30b6a19d433c88b3115e15140c082bf1202248c2fd815b830202740ad8138a0632a84552857d154e18842cf849b096940567849014a05f2b6442c8ac8a02b40ac7f79015205a2a1280ec6830d124072816ce6d14d940ae445889115ed40567f7901520322b62814c89d11420fd45be50199cda2a2a80acfef202a40645865027893e24d449d88e50d1e12d2812c90f121540667368a92a02b3fbc80a901914d639b45295019a03217548118add1dfe179455b9021147d408e2ea85db0bae290c77f8abb20430e5443f50199fde218c80c86bb1606406e7368a90a01f2f4c24a853d0a762272612c30706520cc406080bb07920f4447588a111fe187c80746bb8afa18842d985b50cea1aec6124ca9830204cc09b81ab19520392612c545184a1a243438683006e364c05d901a984b15f4612501f91da249a80ec0370a96406e25a80091281406657490179cda2a3280acfef15ee404e7368a8ea0231894807c49d0b3d3ff64638ffca01b29e4805ca770c6229d2804cacd159618c4564500795f61f3c57e4ffd9fde2d347f98fd3169a213c7f78b291b063ff2802c9b313e6290c2a48a40969b2c845818ae91fb62d3456c4ffd96523fcc7fe8ad7160229a44f58a2b16162bd45588ae715063bfc56288591dfe18840f188b3082a104c80283770a9315f431086750cf2152448089270356056c2fd50058cf2068c237900187920cc27fecff31ffa315c8008a5f14c2296452e90038c4225d44fc884f115e1e7443387010e1e299c33a86790ad2068c407846f07ea31f2800c84f06f229cc53c8a7b1fff1c4c7174ffd98ae3fee7fd837f06ea29427fdca5706f229c27fccff906da0de45364ff994a20d8c5294ff786f221aa7facff31f653bfe1e58efe9fe7222c4448aa49fe3222c7d94fef9fde3fc4575864515b93fc631a863b15b53fbe5818ae90c622bda7d9cf0b1f653fb6139875e9fd7197432f80149fd3155c2b084f69fcf3f1424785ce9fcb295c3888ac297670a045d94b2f90d621a4597871314be177452d4fe38ada15ac47e4fe19fc2294c1c18a369fc30dbc1b68a329fbf219c427885515393f760cc81529fb72c343898a6a9fb3064c0d94fd7859e0b4c0e94fd5843e1bfa7e9ca9b156239b4590477f85021dfc3ae4fd18efe1d6a7e7c0810aba3f363b189f105053f2e39186f49f93214c4334fc78ac2157424a4fc5807e00ec2e74fc39cda28da7e0c5610995361634588571b093efe7d98f0b1cda215c54a4fbd880a10445444f0b916639b47854fbb9cda3ee654c8fb79baa2a5a7dac19902a13ece54f8c59150d3ec634286b09ddb00b47764e6d90b639b27d7c5650fca3eb603e86689f5700b401583449f531a94332c31510811986332807f0cc13e9e03d80770cd13e9640288090eb53e2e41785b48bc317847c54fa3833a03da7d0c69f0de92dde5bb8afc9f3f1c4438a8b0a9f3b0c5442081c706813e6e1a18349062a07fa7cccf9914a60d9c5194f9986fa0d9451b4f978016003418e4f919482037454745e19f222b742f08a429f2b0a6c3ae4f918bba17a451f4f8f936217744e04f8b96022b9c2ef8a4c9f1329e453a85dd15053e1e03181509f0700b401583489eff00fc01e86fe8b5f16bc1ab49e5838627927b7c70314c53d6e1a28343055207fa799c72711013bfe1838ebf86e237ca6c0c3ff06ca111268bc519092927c63ad82a10ec527b642f89e093d306a41be844a93cb0a740fe49e1861a0ffc1b28bc893bb177c5e049d983c22f8a4eac8dd1dfd274634f8d16939b1c3c6c049c58b1e3afa00ec9a5003927064c689c4937b26244e049b9930a26f24dac97d137126c64ca89b4932326a44d84963935a258a4b0c9a112c1257e4bc895e92bb25c44ae4959933a25624a6c9991299))))) (q (q (q (ReplayFast.packedGroup 6 0x3f145be90638d4a09dc3ae506197ce294a81dc8af2076416e4ba89f91a16299c3d0905aa0bf15ec2da505d87960694223505b81f6299281ec0c1064d40b6816888b15b140b6011903d205941660c98470a0af0054008803ca0ab1a5438c86d2a05b2b648168ad6a0a31dc42b687f0a05b29641bc902d0c764064564504b83c60cc281ec02315b228344c48a59205a18bc31d8ac90b1a3c043148bb520a240f45678799209541461ad837710fe17bc51e504b9312283444f83c9182a2ad4202844505c6386456a4f01914222747808616a07b078c4c48a0d06623bfc1e48ab5113e228468587650c562b545be87111cfa2b4a816c989141a40b45678d09196e2ad2816c989141a078c77f8ab51a162b543888dcf15a603ee81486290c5603ea80dcb7d113d17de2ae8bba804740ac01185f71509404e2f18ff910d517de53c8a770c6a40b2160c5eb10fd008e01182c10bee2c04801ca5f207a2be41bc8fc390d2297c380870d0e2a2bec8098afe9caf297c41c88690d021c04386871515f63f0c57f46498f7a1bd22fbc2c1159a2bac52f8b03004640ac801901b20962be482a8a43017e395c2be85f70b45188e3d08be68bef0c1c19383d30c92191c31185f720a141562f7887b10fe1c6c1ca8afb20a72aec4f68a90a0a3285c4c989d7060e0ca419381df079223a45ff8b6715fa104c13583a8a097297c0f19003060e0ca477f80bf15764084521500386b60ddc43f85ef1485244e57d87a515fd0b06011891314d62b6457b82c1209a2c82160cad90c4215f453582c1161a400c69c8a4ea00717bc43d887f0e360e546128b14858334e452785ef10fe0e541604913804640ac801904b1225413e313862511d1412e80183791cc2412a826c3791cc1412e801904786f2406643487010e261c3438a8acf15a22b54809c6951f871304636878d0f921bec3698d2783820882489d02b1f8618d4320863f1596263c4e98a1315ea244c5768d2716ce241c80c8a412026411c69c50498f4a2f9a823c0bf06ee189c31288fb07a2077c19150138c6a15fc2c09012a03317bc43d887f0e361cb41ca8aef15e61e945b9501393a6263c47381d72031349e20988b10f3a1ed48098af0922718d469390471a7229042f7887f072a244a823c6350cde411c52085ef10fe0d6c1ca8ab91f7a354a823c1e320330c1c80c4d278c6a18bc18385791a4e29042f7887f0b9a0d6c1ca80d5151e3ef41aa501986ee38427e1d02b1cda3f0c5475005817e37e27e1d02b07423f4c81588b3080a104c20a9019208a3f0c2ea85ef20094116310857d1a71410e2bf858111c940862f790209f8721fc82083951f8541067368a88a07f2af438d8abea007296452e8635207e29a4457879d200629848098a651cde37545318a670d2a1c6463650038c6a22cc2028a5707fa178c6c19002a07f297452c86210afa36bc52b903f10fe0e545198d398bca34e281fc5d50bde168c05f8a32a07b0de461047758eea014c4ab503b996e295a81ccff910d140de50f89df11f940d639c8b1ea063360454e502786f221a280bc6d50da20aac0fe49e985c627a2654c20f1b09309654e89ed158d008e0118c25165232a45908a6b1fee2a12654cfef205640b48158fef184a2ca480b90151952409c52f8b0106f22efa813d02b074239b4457879d204e375454586211fa640c43c6880f206715a433a50319fee299a813ca651fee2c6280bc701115e405c3ce8e6f2026219c58c50178e021c744338b12a0271a5c3c1875b1a77227444f8bd3201930968158c2515d22b6457b8a850af60c1c399901516363bbc5748ad90af62c0c31085d7162a21f48098d3b149d404e1ad8395158e0f2c2cf9027066130967f7902b202e1ccc80a8fef205630942ea8ea52026175c57e8e6f15f5404e5688e6f15a530967f7902b184a404a813c49703aa3432612d0151fde40ac6128e6f1cda2a5a80ac6970f06227444f86d10a7640360bd862c984b3fbc8158c251cda2a52803c57b0b653ff6171837108893c9e1ca8884984b160c2d984ab19aa2d3634a871b0de92cbe7fd886a92331e3436849158ed623a2011c6610742008a489ceff1571140e390887c85b704dc5c742c19dfe2b1a132c08d011219f20adc685107103ee5be8c15113d008e7fe83fd169a008c5538aa114aa2aa45378aa30bae03ec7fb8ab081f72a941fe8b8b0f3a03ec0ad888d155a31cc3e78aaf15561c44370820f150d056e5c5879d154a2a9c55186311542175c2be86210b6616d433a8679030215145508aa50afa2a9c3108a03138625fc2cf85a30bf617e424e849b018202fc05d815b1242248c487893f11d6245448c88ed1202039481882130a06030c13282db058103ee341868515561f3c55640238046402435c80fb165240346548f270c622b9c7fb8a5a8d732be456f863115d903ee806830707fa309407d8a5b15b62b742be891281f70c1c1fe857b0d7218c44c789d3142629740f180fa8d730c1c1fe89d71326285c52f8b8b03c6401c35c859f09364052011c0231122223c5658aeb14ba29dc56d8af10bae2cbc5c582d50f9e1f5457786bb084a2ae450ac9ed151d1aee50a80150022004c499402380462ca435d8b0b14c23fdc53d46bb96521aec52c8a7320473fdc56b46bb8d762b9c52d8ff714e91aee79386bb14a23ffc54146bb8d76) (ReplayFast.packedGroup 6 0x10441af8be720d20f2c1e88ac5209e23745b387ad163924963358ff683af222c01183a103ae39b47e98a53209a2a2a0ebc1d714d2404c52c41d7924a42cc1bb863f0c820c1c2f280bf215a41844d389eb153610445f39085158a237458e87ad03ae2d9a492c63b208e249404680891456178c33f49258c7618fc320862f209a269c4f58a9b15ce10441af8be720d216341e583d307a22b1446e8b1d0f4a1eb458989071fc624940d5867f0baa2dc285ac7830dad42ce7c68ad683af34e40eb8328a1632b5c55a837911ba2b54857c7151ec5411e56b9047159142b604680890cfd42ae20a841316cd42a64fe8011002a004c4af50a782ea04b284ec6830e0e1ada84dc01312913ffe00989909df71cbc3694b2f8f5e2c4a2c3c411151502762c3809d0b690cae060832a83af075c845464b8b0202ec2d1454f8a9e16ca2ccc64b1911008e0118599150a29cc4458a7914a22cbc5418fff1df6427484d8a709df7222c77d88b2a14b1a7437f50658d0a29fa77dc88b13fa25e4317863b14ea1634780862b213a29c48328a35035227f44bc8449088e0b8c1e48efb1501428e54087a514f9428653f87a1150141964fe89790b1a3c045da862b0c520e848328a6d213f1e745f3509d93fa25e468580fb150229fc3d088b0a1370d9453650999142227c3cc8bb4a12f1a543694fff882229b2597ca7914a2178c7ff8b2ea12b1c8c6364b2f93fa25e453d8d09165d2f86344868711cd16660118be1159a297c183909515760f2c1b885991dfe0c9c57c80bf2106290a72bc7af15f9166652f909515760dc45df8b031116297c84a8abb07960c1c1b88b0120962be4193886b0b32395a84aca19132a342457c81e31a16341407d8aff0eca2bf43888e7ca1272bfc3d08afca1231014842508da09e34e4845c57f0b02239a83ec6970da541ee4838b67121623ac47d904f093141862f28caea05b07241414c2386aa22cc06a8c229d4f03542da4be1a05a008c5f0888b111e2c6c5358ea7164226b451880fb158e418483e506d91ea082c0218236a0c32ffc3c186970e66227436982a917693a9e445904d14d52f865f08a6b209a2c84830837106ee3a9c563506194d60c1c830907b149e02fc8369087958e42161e58cf8a0f729ac8268b2120f62b1c83e90838be2395283eceff161941ee07c8ea6a0ef15ec574506194d60c1c8308a4f017e41b456383cb064d41b651889ad1a1237e4586506194d6413459080f91d4e409656383ff15393a9e5358a31135a342483a8d05161a1d945be81e320da39f458d4be197c23a9c8128a6920c23fea839c63b20bd41864fc89751a1229842f18d0b14ce1c3c59350259d4e2f841af8379153540062f684c10b9d3a9e5f090011d4e3984812503b810e022c11c5025a04a104454d5025a07622cc4588c4d0c7e190451589eb060e0ca405d80bf204a2a6a81dc1e31cc226a45168d09161540065f0903b200112662bf84990b3d40ee5f0903b0c8218fc31d8405116241841e58cf91cc241a61838327017627ac515902586aa0af481280e6a0c341842f18a9aa0c321ac54d503f8bda173281dc8b3080a40067308ac49d4f39845344be1a0763a9c1af837106ee2a245f0863b140241c4834903f200234125f0d08320762f841bb835f207e41848009084a0c3227c44e83f320f540fe1af81e320d12f861bb835f17c2280483481e320031d9483a906d0d661a144be8b7d152d2f8644f889d07e608b45da800b001a003c4b8902117c22702753d03b074241dc81f906120fa18bc31d9073200208b47538a111452163476686171d922102800c30707424004843898d204238444b85087a0ea342c7088b7d176a18a43ce908d0f422b8c3148bb516fa41945245073860e41ca83ed07d210736344595001a002228283ed08311660ff4736907ca0c341dc1d09087207640fc8309082a11317ac752506186620f241e590611141420e800889ea07f07540f1903f210a227c44e83f3045a2ed401789990db2382438d89a50f4a267281fc1e307423c2c317863b210e420c81f508780aa015c11683fb1141420e84390830f061e643c68bb51e02163457287a115c5420e8438adf0b1a3c043158c7d210540fe0f181d50f3a0e8444f889d1dee18ac1fd82a521122af481f908b0da62b0c34a908f8f4a2afa844c8ad0c7618bc44f82a5113a18ac11683c903c61e7418383a1064e02fc844908b1be2423602e8a4b20ca2b92845c72d1021422602e8adf20ca291281fcabd207e1cb43d28ac2a10b421c8428a1d1d4e1e0c51487a11449421e4cc87830f1a26843d089a4a10b41d46848d0b21072df4840cb090f422c1a83fcac10f422b0a83bc8af0c7641dc4588be707fa2dcc6c6830720e641f6183833106520f2405f88a120f211b4153907b92fa2ed283cc395146d41de81d81e311622f9c5b98d8d20d141d63158d06a0e7227c44e83c907e608b41938bb5017e41c64c6902112e141be1e881df066141b6388870720da342c4b8899d0be231a2836ca4b162241ae2f88ea4a0d32a4c4be8d08a0cf17ac27c50618eca18ac4c28bb516fa31f43cc8ac115862af434281e320b71c44359503b93f225d481d862f0c76296c2c68f01176a18ac31483a120c21e74456905b14ae0f2c8328cf9146541962c685ef0b9a172c07680eb02a218742ad848b0a3a)) (q (ReplayFast.packedGroup 6 0x3c02f8b5318e6231c3e687cb224f147404181970c39449624e849b171d448e39986d4a2430e247c1510d8bae3fc62bd8bc09be737cc46d911d114137ce88689ad131a003c006800b1fe237cc4af4ff1932a18ec42c83131fe226026f9d10d135a26344ca89890bae25f42bd863b130a2f044b8805b005600a4007800d00160d74890893322464494091812510ee22841e48df2a24b20fc7d180f7032a185a891c83f036a06348888616a2432224664511f8fa23f3288dc4fb0bf1443646688a1079226344ca89890bae15ec02d800f001a002c4be911d130a447c19783130756257c463835d1f4644446f98bc112b937ce4268303107a00ac014800f001a002c092812310f20e5c77689491be62662197d11d00b6003c006800b1f2e0cbc886911b12b9447e46688a1223a20fc007800d001618bc3188b8b118e24cc1d582d50c2e065c215511d801a002c1f883e10639446e4be8f971f060fc44c2898107fe233443f8303001e00340059117223317ac4e0511786ce44564308bcaa2270644463510d919a21fc0158029001644342f78fa3024644460c981b4a21f0e3c65e510d9716231c16a842b03360644091510b8c763fc2884cf83114208b45da4b6f8f3e2dba73ec1e51cf91e163c3878500cd441e42e85b6a20b1ce427c4555891a15542655103895e12c45b4510187ee0fe40334be5913e22741fb83f917c9311644f889d0da605ec62250ff8a7a227287ec3fd078143ee0a3861aa18315ec2ed90c0a1f3120c26550f79bd62c3287ac16f078943ce1e0829f078d43c672383c5059a3dda877c1f90da543b63888fb0a1a3212c86850eb8d6643a641a8324a1cf142c4488aa6a1cb142c55350e39432004c00889b0971b07745c646498d3a1922870c3871949437e46a9020a1bb0654078418b83162d9a86dc35505760d5a825c737008e13d25cfc68b173d3f3641e8fcc9913004c00a803a8c8f191c644428f86f2412a137c57d0bf506f60de828f04dd43663878a60995f179c65750d78f4a433a86ac2dd0889434e1b98d2c92230ab41fd464f9222193a820c88b208143460f18dcea19f023404587f8986b1e5c61a50cda076078c50d50cb9baa2c62864cea31625431e01b80330b6d0cae18383d3065537b624e87711bd92ebe3428bae85731a5415c50c5911632dc56150c386f20dc456250c1817e169285cc5e314e524064808a85111629e401183a12172236c5388405217e18bc31a863b14ee22c446c8a8114a229d42c688db14e20b8c542879d0f421e9453f8a7d0d3a411c42085170a3242ec51a85ef085a173405580ed12be42a40e781cb05ae1d741538300a17f418453850bd8ee21fea85dc37d0352112285cc901150629e45398a51004642e47fd88dd15021c5471750b992022a0c53c8e6114e542de1078c5a8d1f1a3c10586e096571a743c1871d16561d72859cffb10d140c62028e149203075c0119031120142c647a88fea063236c56383cb14d6236458f82e3206124060eb8a6b160624045904efd8ada14a43f84efb8d2e3bea04cc09901cd075e01181d71b5e3bf2857c5f1197d3bf652f83a111b6236455d83cb06e23bf2856c7330da542ae1bb8d2c8b0b16142d94fe3811a3f8a834c71b110136be0eb888b060e008c6d788db14ae101483486350c76297452d858d210a28cc2f78a5306ba308a837c129025605c40da506991b6418452b4daf83ae36bc0115061880a337280fc69d20071c9c6364daf91b623648018daf1ffa2ae431a8f0aa007400c80f504d927a12ca799c5f11e6511f623e84b4a03f407c785863b1ffa222c1838a3b156e16342f78fbd15120d7c6114f0b91163c2a80fc88b060e2b0c525840506e23134572858d0bde308c54c5003a03e400a823c75b2047225430a501f91163ef44598c4d116218bc3d29085156e2afc80cc58d16e317ac5b850138d0220e2801d09115853ff62028ff787963ff26d7c88b15e636bc5614fd38aaa15da7e1cfb50c35105620a8614999f1dec3684b978dae27943b04b2b93ca1b4a493c6270182364a492c56d0ce924061bc8ff70bc6406459447ed8e321a543c686d283572c643428b0a830319e433a8181035615b480f47ad81aa0d523d5c207199d15260cc80b2882b066430d4413841e2c4a148ca8911ba2a620ebc88b0046075c52f8b0106f20a444598405157623748578afe8523008c14890031fdd0ae638e8c6c852318bc52f8acd1fee1754595858d15222f9c1488abb11ba2bfc3d28b7115f50a4652f83791dfe3f0c57c41d79116008c0eb8291116610542098405057227dc4db8a5d14d229642f18b970a910a4631a8a5d1596413457a41d79116008c0eb82911166101415c8a6914b2295c2f1862711ba299c657888b115e27dc4598413082a26dc3d58901124e178c20281ab17ae1fb433e466b8f06229215cc88b1166101415c90b087a33f8c33e42b9911639b48268a9a8523187c183862f0c760f4452c8a5b0b1a185c09789b712e627dc31f8641111619ac45883a9074e0a4415c904f16cd19ae2088a5287a319ac1e8902306ee19ac33780bf0f5a021c08347ad86ee18fc320888b20c2269c4f58fd31162421456288dd163a1eb44928b669fa741844f589a706ee18fc8558925a0de413a1e8c66b204619ac1e88ff714550f4631d863f0c8224944d389eb1536) (ReplayFast.packedGroup 6 0x26f2400c27f0eb9063e007800d00160cbc4c88c73031d03f60d180d5005600a42ea80fd024a25c20c7c801031e0d6c8ad800f001a002c1978991107a21a48aa87011dda26644c487050bb2267484a89c09003063c1ad800f001a002c1978991100226b4427915322a938ce4458e849003063c1ad915b001e0034005832f132220f4017802d0f8a256442888010dae38cc4cc4801801e002c00687c512b20cbc4c8885122b620f43fe88011dda2664382886d005e00a42ea84f8a2b7003c006800b065e264441e802f005a210c4cc878d0dad4566389886ca2a7454c4c451578f7a42528aac00f001a002c1978991107a21ac43788430e023bb44cc418f801a003c00589bd031e452e007800d00160cbc4c88c7390aa26d20c7d155031e0034005800f18e6257c1978991226a452c007800d00160cbc5f48990a28300a40169140a297003c006800b065e264441e8029005a1c0477689990e26452a89ac3631369063e007800d00160cbc4c88c7312be211c0178029130a0dd40c783c9113e1e344be899910aa21ac43485d50bb21c0438289c109ea13044ce4d2d908e30822e1c19f03320f0a0c7c00d0016003c639895f130a0cbc4c88375108e0c0c0c78d2d12b9063e006800b001e31cc4af8985226a26b48aa832f13220dd4423805b005600a40c791571382170c0919113a222444c0da45c38b8603b47e988c2a2af003c006800b065e310c4c8418f80b600ac014818ea2ab003c006800b065e26448a9c5e3132944d6007800d00160cbc4c88375108e213c6578971136a003c006800b065e2644427840b187e00ac014915498e7003c006800b065e264401580291f0625f41e48c73226a26141b4898922a617542f3897122ab04b40d18446a2a7003c006800b065e26448a8c845229f0da44a7514b92ea450617b8260a26b0fc47c14fd38f9a1f2c0414c7392fa0c4c4c08f83001e003400583ff22810cbe6398fd312f20c4c4c0897d065e236489a83fd082226b446288c70f9a1f2c32f8082a26b0cbc89a8fd312f225f4189898118e6003c006800b10fa21fc77287210bde25244ac895d06d63b7a197cfd312f244d47c1800f001a002c197914187e226e2197cfd312f225f489a8f83062610dc19789ad1302003c006800b003a452c4ba9141229b1ca48248958a2973f4c4bc897d226a3e0c189898107fe0f241b28df0a26b31cc2f59134a2931bd48a3c6fb0f92088289acfd312f225f41898981071226141ff800f001a002c1c6894906b644d48a389a50e423b7c4ac5147801e002c0068fd312f20e3c4ae8995071226140d4897d062626041ff838d12920d6c642513590f63f4c4bc897d062626041c4898507fe003c006800b071a25241c7895d11b244d2611c85b184544d64ca800f001a002c00e912985c642ea7e9cc73226a236446d8fd312e217bc894914580b600ac014812d025203b40da51438d0e1a244724fd3a26a31cc4c488db130a02fc1b988d9109a0c0c7e9514180ba00a4016825d04c20b1417e4fd3801e003400585eb1fa61ccc39f8df99bf2266289acc73226a30aa196c1e3065944fe1e48326a27b083c42f86e0a27717bc89cc39710fd44d6380800b001a003c63985eb0e661cfc393873910fe26644a48959003a078c89a513785c608ca89ac35b18e6262442685ab06060ca405f9071130a25f471ec2e31c7944ce462865f0cba108c0414df99bf22522898c2e31b0144be05f912b909a0c9a5b7c68b16dd449e2bd8df38bb62f026f7c1e30e2243aa639c98d107a016c017802b0052003c006800b005a26546f9861f18e6449c43f88db112a22644c486d71f0626644af88491bde25c40c7c12d0252063c0da5127931a2654007800d001626242ea91270be244ac4ae512d8efa1d6a7cbc00f001a002c380871b0e421ca44cc801d21a22522639c98d18e626b47cb88d910ee44a643a8fd3805e00a402f84f51fa613e27cbc9951312175c2bd9127001e00340058f9722522572895c57b2253003c006800b178226d27cbc83d001e0034005802d072a0e5c4be89851292332444389610be221ec7cb89990f0642b27cbc00f001a002c39c8727003a25643d28bd498e726344ca800b224e37cc02d802b005231cc4be8fa31f2e26248868971072a4444891c5f102493e5e4c68f971be6002c6398fa3119a2654893897d132a016c015802900be2624316910d0cb2196c30289710106048c21381b5118a0f8416783c2a2431c9c43e4f979be631cc02d805f1f2e196c3165109841e25227cbc98d1be631cc4669123118a15943318981119a0c0c02e800f001a002c4be8f97065e443c884912112ba0d6c4c283ff2229448e4c68df3001600340078c73119a0c0c02e83fd033e448c331897d1f2e0cbc887910912ba0d6c88a512380b6017c32c862c98e7233441e805d005e017c0168b8b224631cc3e787c5065e227c3cd871b0da931ce891805b00be31cc3165123919a231c5c582d5107a0174017805f005a10a41d58083113e1f2c3ea91230f35449e41f800f001a002c317863b0c6226b449988cd1716231c89382d518e610a41dc80830abe1872639c8cd118e44a45c582d518e620fc215832f00fe065c44f87e10e921872894c4211f2e0cbc8904c7391a631ca893c83f001e017c317863b135a230c46387cf0fb21f6c8934c73907e))) (q (q (ReplayFast.packedGroup 6 0x24ca00fc96b12ca003c006801f00161884499858d0b9e17342b0862f0cae020c15883d09bf3008c07c831f10fe21ec39f839899d3008c4c2897d031e016c007800d00160ff41ff840b128a26b446688c5118e195432e865f1fba020c16783c68b5b26544c485e5017e008c4c281a912fa0d740804451932a003c006800b137a25f406e85df004626140d4835d017e040202fc87f10f61cd41cc40238046002c006800f07c233a44d488db11423d2c0168f4912be11444d6897d223216b44ae8361132a0c140c7805b001e003402f800b131218b442680bf227e27042c6887f10f621041c986bd1bf144664ca800d0016003c8ad9118865b02fc196515ba2b617c44b8515b801e00340059141937a44fe31d910ca267237c39c888499d3008c0c7802b005a33a44bc83db068d41c611086f69baf088437f4ce992fa11444d68ce91bad3e3e3d98906805f00bc01690709baf003c006800b12923e3c4cc802f005a375c838c7010e1a45aa7c7c7131baf0d8c423885b10d136be04d81389a1f00bc01687310db133a64be8451135a216c007800d001633a4687895c8d5b211c2d283290d5a2fa2687cf8d132933a64be8363108e11444d6800f001a002c1c88ce9003a343c7b14ce980460f84014800d005a0bdc8a08c3f04ae1c9420e8226987f2374674402392fa11444c080231bae25c4007800d00162644006800b001e45944af8363108e26b4208830d10b600ac01489951b5e0e441aa80d5187e04a26ebc00f001a002c4c88995135a216c007800d001645947c6895e88b32134822402392fa11444d6800b001a003c8b2895f11b62604445830d10b62624426802306c20d7c83889750af630cc4ac88391e6e1a0c4cc40238016003400788db12fa11444d68995131245944af8981111610440118459017e31348384023801a002c007916512be236c4c4884d12fa11444d6898110b621fc1c980228b5b00ac014800b072a40840968129035e03da22cc8db132a11648388995001a002c007916512be2134186913f11b63e3c006800b001e45944af884d1bae228222cc8db001a002c007916512be213418683270792228430f8d39001e0034005857b223111462d688d1118a457400585ad22663e8c4be845122c226a4006800f22ca257c1b0897122b623448b1897518660d6c014802d0846089c22c8256927f24fc25a445192fa16b48ae913300163e8c468800f001a11444c8916d118a108c21280830cb2165a228c00d0016003c8b2895f060a44cc4c688d100b6017c46283fd084610940418659222a25c48ad862d08a22282899c8d1226545b64be915d0b5a0034005800f22ca257c4238855060a23440c78841118a1a042108423084a2604041865d0cb2263449988911b1545762d6905d91a2230a7c7c5d70bca41c26b4c0e30b6916b62d6916512f116b64be800f001a002c2d6905d22ba264442a842500fe017c1b188471f1e270432f88c711ae00742bb8869005e00a438087091ad226727c7c00f001a002c4be85ad20ba45744c8807d005200b47c787011a1e26943e28959044e1c344ba82f704b5343e380802f005a1c3c3848d0ea2d734344ce4f8f801a003c005915d132216ac7c7884706c62154436515d884a003c006800b11aa231c317865f033a064c4ca898d22b627744ae50d18e2243428adc02b00520e54091505d8b5a41742128eeca0bb003c006800b0cb6197c8ae45ad92fa16b404082cf0fae1f6c8ad800f00be147482e800f001a002c6da89bca2b726848b5915b001e002c006895910be3bbc8b2895f109a26f28b5c18f001e0034005888f22d225128a9c85f10923bba6dac00f001a002c2be857b22a52c9642f836d181516b64be805d001a020c2b285630ab21f643ea8285164a003c006800b1b6a2684468915b22ca16b44af4db5805e00a46da45ad801e002c00689590d16231c42f879d001e003400583fd22d625d479b899122c2211c1aa86df10da03542d685d50ba227028b5c85f041e458c1a951698842459e1f083bea2cb063c015802d07e20d1a8b0c18f06b60d8c8b05163831e0d6c1af91619f5625e28adc00f001a002c186915b0842251282ec8d100b6002c82e515f8842231a8aec9330b062632592c0830faa268400687d9001e002c4ac87cb0abe15944be805d00b6017c4cc879b164a26a446a915d20bb231c82e842102a1457646a88c708422604186888f1de2212c5f68978964b020c2b28b251dd9456e0c7800f001a002c1868305128a25e41ed83be9ddb23444634b2581061f5402f805d0fb2003c00689991342002c4ac855f0aca25f44b6805b08422604592830d111e3bb482ec579001e0034005861d126615f44de4eed90863bc2201c2c905f50cbe201905c831f003c006800b136a003c006800b065e264442a8eed031d149e4688d1882c311240b0844482c714942938d3082bf059c223816302be364a0b3c16702ca364a8aac79d116d44761d882829f07234444f4eed801e0034005832f13220d6c7768363137225e488e8f82a2a7270432a8932a2971f6c041418f801e0034005818f003a0cbc4c8883d005e00b45ab89990daa1c044c4884510d131ce3a883c2831f003c006800b065e26448ad818f229623744ca898518e621ac776c00f001a002c197899106d226d2639c00f001a002c19789910bc6) (ReplayFast.packedGroup 6 0x1df400e878b00f210dc17e892d16fa0fe43c18039136234cc065833712ba095c89489489a67002c01e80391f361cfc12f4d0f80160fe44b1807700f2343c4c8838911b622840ba817908de0d0c18984349a1f2534387884f171f2e3c4d84c4388ae311a5c7ce2f13792e36005807912c23ddc6998ed09647193420788b693d318ec33a49ad893a126c5c649a98b6e15342da49a197c627644d049a583c226860ec8b8e82cf15ec2d281e3133a126c1948323106a0c2c0b386b311d60a6447f499d83ba0c24194499981ba0402400c69d0fa620024cac7cf1189263646788c493131c4c437498587aa0794191497d90963bfa4bcc2830eb925d62c186450b6925c60d4810092db1c044374929911231022e2c8cf118d114646a887c831f236c43e40fd8c5e231a041c85920e501762bd85b6805f1854016c5650eb500ae3ea8659119500a616382fc8047232c40288c6803f1764621400f85c61c2c3f9400d8d2e42d2005c18f12da00ac016801f12f203f44d2805d13320d1c00589751646343a005c00f0016003402e89990046264401485d5010600bc437405d801e003400580231322210c4be885500521754041886a8047020c00f8979004626140c7802b001e0034005802d068a0d1c1c6838f079225244ae805d003a0b8c6b3899480bb01744d68023130a25f4205800f0016003400f8979031e00ac0168345071e25741a383c90106114202ec029031e00ac016801f12f20d1443b8023130a25f402e800f001a002c2e283fd07fe25144628e2b118e3f4c3df828503320f1a2e2c00f0016003400f8979031e00ac0168345071e25741a383c90106008c4c284519c2a2652117c861125100a64be802910aa217c42d89a9133a26b407e89a511a631a207ec02912fa21544d4800b001e003400f8979031e00ac0168345071a25241c7895d132a0d1c1e4802313d22612014c00b001a003c00f897912fa00a41868945031e00ac0168da68053007c4bc8023130a25f40c7802b001e0034005802d00520ffc6d38944805300a4041c01f12f2063c1ad8faa80b723646344029803e25e40118985031e00ac007800d001600b401489a9068a0d1c4ca838f079238544ae402992fa0d541a9801f12f2008c4c2818f005600b41a383c9088e111407e822f10dd007e00f897d004626142e289ad081640f200fc02300b62624015801f12e200a44be830501062634430898506ba17144d6840b06aa0354228812293131754041898d004626144be886106ba003c006800b2296444c041898d132a17144d6863b004626144be840b10c2007c4b8830506ba003c006800b072e21e44c48949109a15ec1a9820f133a455437b86810d3a20e444389a0a227020c4c685c5135a008c4c2897d08162184666c30506ba33322e2c0230b8a444c00f8971005600a489185c50016020c07b8fa303362ea2889c05b119a444a81ec97d01062634430801f12e20c14011898506ba016c015802906aa035422881249b6b0f540ef832499d3109c1df429587aa0c9414a8444929f02ec04f45c592fa020c4c68861132a003c006800b132217740118985108e1712228c1a3036a06440c684508b8b0d744354083803e25c4011898512fa0d74007800d0016262442680830baa17bc4a789908107008c00f8971010603b44c4884d00fa26144be835d00b600ac014800f001a002c09281a3222206440c68ce9135a231c4658965128a063c02e800f001a002c1e382850f7e1f3c466801d0b8a2562228c023130a25f41ae818f001e0034005844712ca0f242284ce98046007c4b8808301da2654005800f001a016c014802b024a44442e6858d126625f44c28981911216f631a8c588107003c006800b137a008c4c2897d010626b400f835d0b7a008c4c2897d010626b4205885b00b606d400f8971060a0d7401580290f5a04922dec84d10b625c4007800d001617542f7886b1321020e00f89710046002c007800d12fa26141ae80830baa17bc66c89908107063c00f89710046016c0da8ce90b7a210432e80830016003c006897d130a00ac0149145024a03542e48989109a36d442a885f135226741cb903d0d2a25244cc915d1dfe26028aec4271f2f23344624db58016003c0068ce90caa26546da884d0cba020c02d8fdd12fa008c4c2818f22ba35fc4a284271bf20f1c4d086a7059e0b2c37e87011f2e38bc4c84d7f860a0d746bf515d8016003c0068ce90caa24cc4be830522b917165ad89908b7b00ac01485bd0b8a04928aec00f001a002c34086950d2e25644d0885f22b7223441c51198b9213c2674c97d2232008c02d81b5130a0d74007800d0016456c1fe8ce9118e232c4c888cf207a211c00e8b5b12b1456e00f897112fa0c14011898506ba00ac014800f001a002c1aa80d5024a17542f7914b989e264288cc85510be26a44ce8b8b207b1f648a54f4985aa10ca6fcc27f084e0f1a6a9c861060a0d7420480e306a925ae42683d7207908be16c8207005200b4380822f04b625d24b2c35d07fe354a2d6c7a11da111461e0894487a31ca444040db893623aa00fc995001e0034005801f132225f442a8f8c803f002c007800d08a227042f58023130a25f44ca800b001e003422889c1131233a46fc8cf907ae0f5446689ad11b200742f281a90b5a035406d801f0cf218bc31a85cd0b1a)) (q (ReplayFast.packedGroup 6 0x15c3f4805910f61af43cd8747118a113450483fd143a1d941e48a1906b601cc03880752152212c6f789f9072e33e44fa519b9bd627e26fecd7714423b545088e8f143a21246fe51998c5e2f028cbcf59044102b605680f6a32b02440478071232704b409580a101ed4646265848f09161d6a8c7c2f7102146361fa89aea3170f9c7a045af90c220dc2d7518990ae3b428c3c2810ec146061a2834102ee46028c2c31306820f961f183e500cd460e18a869b068a0d0436986d502ee14f48c0c2ad00cd256e477895aa2ff1c3c7ef517d8e5230328bdc38d071e01228bcc14702f945de02484f2a2eb1a6c36b51738b2a164c4da51718a7e05ec033516f82d2054a8b6c3e9113d45ae450889d07d631f28b2c9af07f22282874d0e90d6d458e10e86f6a2c323446389155228a457632f9159884a231a8aac8d1229b1f6c21188c4a297235461951459402004c00880151369450646e82f710311ad601380250d69448e2eb910092bb27d400980150022257288ec30510c2212c6e45113860a0d741a951098ada18944f45101834e189c33c455589f2155427a50e9903e43a285ac79f14fd426682b886106a60d5410780dd148d41ce5288a7d14da29c44f68a6ea0af2b8476f8aa29a5f347c6974be585c223f22c2c4790b09002e0058be4a07b002c8804c898016322261ac00b18691e160058784a037002c80d4c4580163112780c00b1e0140a6005909881f7002c07d4d05801634127f3c00b20ad3f4600590288eff002c3bf4bb380162eca03cc00b00f13e9e0058fa69f8b002c7e84077801601da01dc00b007501ee005807a807b002c01e4f7f80163f1201fc00b007d3bce0058f7e9a17002c7f34c61801631824eac00b13a9323e0058c8e9a13002c7794c7d801631f260ac00b1a112f760058c149773002c6854bb580162ed25bec00b17b9019e0058066935f002c5be496980162ee2042c9af010a25a44c2c0bf035226744c28107211a23cc0224fd382f605bc1e144d99112136278ec5330a393b2e44486351169360e297851a97270a7c88e4b8f854a0bf25c6c16d02a126c638a870f129207e44a647ff80162e4c5c788d112c6236c765801d07e201dc03c89b5171a251421a87ff13623eac6c188a512c63c7484f875c9e3b002c4c8801d00f201ec496883d0d2e1a741a1894d12b21f940bc88430ebe2c942988f1d12913eae14e828293633b2c5c788d111b626444b183f11726213c4d8801d068220f4005803d007e26f47178ec10e021bec4ac4d838c4625823ffcb93171e23444b188db13220fc43ff834100162e4c5c788d112c6236c4c88ecb07e201e44968d0f0ffe0aac1a18d83129a07e461a82fb02e211aa5c6cb93171e23444b188db132226c4765801d07e20c4c652834300160c4c4278077125a2e344528179207a25847d583fd1fa6313445888b313821e9431a895912661a747974fd38016213c496881d111224cc5da81f5137a25242f18fd29f57002c1898c47077e3eac0a9503d801624b43d08dd51da218d41fe8933077e3eae14e8bb4971b0c4c6878b8d0f4225825c9cb8f1362236c4c88ecb003a0d6c1c283871292257438a8b92971f002c76583f100f22e3c7d5838505f60a9c44f4fab80162e3c76583f100f224b4645889f1a1e0a9c29f82fb00ce1e6c0bc81f90691360e4218d82971f0fc4450800b07e23eac23a892d171e406c7658077007a00e44da889f186a14fc3cd82ab04ae0d041a48949107e06cc08d8c651f8a26f44c88b29108a21547e9c36d10d53eae00583f1125a2e3c765801d06b60e244c889b5113e30d44a6885516ad2e3e765801d07e23eac23a8389070a26444a489b510aa1c545c74fab87e205d44504ecb9d9626d41c4899110aa0e1c4ae838512920d6c46e83f1136226f42f48845113e1e348ac894c9ec705d40d94eff82de054a765c92d11ba0fc476582f705ea227c0058c7d0f1a3e6c0bc88a09d97002c46e83f118c211d2668c36319a1151e1c28eca8317151c0c54d83803a1c3c7b18961110e1e845c0884f136a10442058363128a26e44af831307c22e323ffcd0f062625144da84111f56360c1fc88a1062625144da8411107a213c68789611dfe002c01e880911ba1ffc37b89b91ab625626c1c00b1a1e2584443884f115200f401f807900f6360c41e8313128a26d42088fab0c5626c449986351cde256437f86fb0ffa1f8a7d5c00b109e25844968c7d1dff16b400e4d838016226c29f892d1b0630d463e8067129a007415588430e1e0d041ad8f629b07226c4278179137a26c41a188450bc6360a6b3c69d0f9e1bfa687cd0f132226d442a8783129a1df400e870f137a26c42f18b269a1f002c4968b7d07f21df400e8783129a1e243c5803f00f200e403d89b51a1e23344508bb502f212a42bb8d1b1a660c4c7e6879d0f9e256442f86830e0613cc370873f221134ce1a18347071a07fa687c00b007a26d44968b7d07f21df400e878b0f0601dc03c803912c6343c21989b905fa102c6998d6706860d040b581ff188e097c8a689449acf00741c7838d12ba252417190bb136134ce005877d003a1e0c3c5892d16fa343c4dc8963136a0fe403c807b107e0c4c6998945071e25746b388a1176a26c44998d1b0c6a3f343ce8d289acf002c43b89b11f8a45044e04d338016258c01e89b50816) (q (ReplayFast.packedGroup 6 0xe5450089f5060a38426c6c849010a2824039807100ea3a048548d8d06b60e4c1ca90049b1b021450488db1b1a393c42b8093012211d41f08a05111622c2802ca0113f227d418290049c9f0214504809501261e743d28a2911be393a14cc1d523550a5e14b8299089530a66148a18a35f23cc02151ada34e080a8d4ce1d1459465634186e09d5f08140e94e4b8c6a179471ac6210cf1020e2eb808293fb07040ff492d86fe3082042ca0110b602144fc8365125a2e0451089fd232938863b988fa9703216c3418707173927f64968a010816216c50c8e1d13f928963d28a2911b23aba496c6a901ea28040398071143208ac03a89810d7624b44168685199231645128a110c5e163430a86170a32392c420492d9c6a2884038807300ea286450089810d761e7435480f5115210dc219822b2352388451487a1144a46b45c0888b140a462c1898281125946b635480f5140202144fc885b00e622a4038822b00ea42a4425890103c628148d6875d114a0a041d8892ca35b27e47108a290e2246ae3b286b2a353280442d808513f20d948caca2d1843210c6104b8180e201cc03a8a1913021aec6648c59142218bc5c04e359402216c3ce808513f20d943d28a291d5e236471a4e958f423c3271ace3514592e062c68e94810b0254049808514522e043ce9195145a1cec46c8816925b21042ca85931259469e049808f04c2070412f51a584c2097c0e08202a32b2e043ce80851452280442d83691c69394e2c888409c6b210c50c822b10d221ac38285dd144242545084b81810a28a47298a2d14020da4421885b081601cc0388a190d5208ac03a8b81116e3b4471988890c5e18ec5128a050d7603d43be8a110b1a185430b8519029e24b4140875d0f7a38d2729c0851452280442d840b045a3b4451288d919071df444e49fd99062842042ca0110b602145c48a2c810b394c04289f5072e17bc62a9104810b394c5068a0106ce28642f288490452021439f85eb181a27f2729ca0d14022864508863b0af6175c72983970be246528cfc729044e095a8cdc7e50eb9061e45981870b694416048808f00aa04b409580a101a12f9616e8be49d9b1e745c04ec9886607241e34ec38b2621022a8c367060a2f2a2a7c5510a9d2e0e2ca8b829d4707cc1a34e958456185c42083131d91392e0578ec9063224b271dc83f0b2203341a34dff8f4238ca5e5c40b1795372e28c861497e338ec22249cd9cfe2f3a361c487108108ae1158dcb1442016436191a1012a023c27c86e709e108ae1158a2d1b0e175436189cd14522fc450e822b145a210c4354bf1845628b45f88a00939b372c510869d0d86287411589cd1459372e506822b145a372c2f18a189b971b0c50e822b1b2228b26a1c8dd1915347e24784ca98bb102c51846c3845628b4361884514191b0e1158a2d0d2a28844288697144a1a0404a808f0d861c0435f88670baa1cbc2788a2909563b0a361c22b145a1a5451088510d2e289434080950126023c62e88670baa13e427b86c309561b7c3ce879f1a85317634a8a210d2e08ac5168095012601cc03a87091452347c3c68c5c9b73053c1e24c298bc628323a3c1f90e6e098235ece2f141908ae04a808f00ea08b435e822b143a1a5434c85eb0e66132c27986c30e8e35cc7254747985208ac50e869514421a5c5128733012a023c34c80750d7a17ac26584f30d861d1c514879f1d2a284442e822d1076016428e807300e2185435d888d171622bc5184c298d7a28642f58a1100b201d41158a1d0d2e1a6428e822d107601cc038862f0c62466a3a3c095012601cc03a88131032234c3f3422b985208ac51486a90d7a02540478059234217ac39c874698533a8c38086a90d7a02540478059234230a42f58746985308ac5148e210dde36e2115c6a90d7a0254049808f00b208ac38087030e2228844fc869d1c3a17c450889f5141a468442484f318521bc405f825f071a27f23a3cdff091e13ca115c22b13fa1fa4354822d00e601c402b80591d02441444e88a10f361d1c1f38dcb146210ac4624dcb845627f4116910511420f9c5028e811412372c5088ea3144221747668e32a20b372c5088ea31442217411688cd143228c431d919e9d471af434e8a0d1092371a6e5c5eb0d7908ae35e8681109608ac34e85eb1d4508ae512822b1b953a8e3518a210d521af41168dff0e7e21cc4fc8deb0eca2272069c5f101a531763f388128d7b0254047805918ba468435e910514511af602c8c5d2342287435e8ea32347233451851a1891212a2751c095011e13e427886e709563a8c510519f9d9a37544578a251116281434e8a2110ae1a94351892d107a20ec039807100ea22bc45b888907fa1aec0a78e5f0c35467620588b6a337185435d4c5d8d7a317446c8a289ba7053c30d4dc3844e096a62ec6bd0e66220434b8a250d2a28843408095011e236c4668a09143228c442b8c5d13f21c2c27b84ab1b39317634d8695045a024c047807300e201d41c683971402089c85489f50816096c67c86c51b851af643d8733143a01d4039807110f621fc62e8a29045a22743b286bd14623b3402b80590f361a748ce90a914421cfc8cd46bd90f61af46e9519d943a0e241c68a091e1a27e235ec7e910f608b4039807100ae0164450889d0d7a1e6c3a388c51d5a08b4450887f113a) (ReplayFast.packedGroup 6 0x16fc02a8a1d0be244141cb822b140202440ea86d31c9e25b4747807500e601c48548a0d109a373c21b8c01119a225c21989010fc60164502405f8456015450e8a010122075436a8497141201d403980710b7e42a4506884d017e017c2f58c391421017e1158055143a280404881d50daa283403a8a19012a023c27b805f142243e489f91a31801017e07c822b00aa2874500809103aa1b4c50c896d00ea01cc03885bf215210dc049808f1ebe387402f83991ac6233444b825b1b0e07245188433077e102c8428a04812301d403980710b7e42a4506884d045a0c144b6835d1b9e02440478e3f065238441e480b513ea17c409288a101aa233462e83549413286402a8a1d1d1e28a45068095011e17542eb85e509ee28444fa84ab09823d7c5109083072e23344fc8a310e16083c5128f6c92db01d403980710b7e42a46148a2d141233c45008dcf072a27d44b68055143a28344268733045a236c6a28a051a9611346be88c710f618bc2f59127142135f62df89009a9730a45168a0911b608b44504d4587c22282678c055143a30a45168733031e28224b6cc29145a28241c9896d19b3236c6194c29941a01d403980710b7e42a46a28a011432178c03a807300e216fc66c90a892db015450e87370126023c039825f234e089a3a3c5e310dd16fe4b68a2d0b7e1d1c61489f88e8f16fc1ad8055143a024c047874698530db4500496d9d5a3a0450445bfa36628247408c29145a25b45168c290b7e33c450845bf80aa287411585bf094635f442085bf092e28344228c29143201cc03880750af216346a586ba8b7f08ac04a808f0b7d3aee2088c5a9b9f217c6e78a208b7f13e427985bf09723aea8d9ca0d14023ab4516885518522d528ccc20718b53ab602a8a1d236628448cc90af1d594666508838f1d5b27d4506857b045a28046148a1900e601c489f8a31119a22847569199118d46ce02a8a1d0e66280450c822b012a023c039807100ea17ac43d84f9094635f479788cd0d7626045184c2980aa287450c8c29145a28342eb85e5142227d41c78f5e9d6f1d947278eb70fe533c66788a0c9c7f0d7471f51b1841e444a8d6c319108146a646d889ca33f0fc47c6c8dd113d3c9e19b88409c9f01543c18a1c9bfb0db443745b98c7616e26f1c84d1c21377e2f684f89b8f39fc4204da1891618526c3c055143a024c04781ed0396096a6bbc38b06891af61cb88808b5f102c88940f583960882056c1cb108102162d78bc080b3465c37b405791be3c9a02ac08514621af4466808514621af407a89f500ae377c02a8cc11bfa283202ac6bd010a28c402b8ed51aee28846ef8055045621046d080f513ea0244047807100b2361c4fc87071b8e02b4092405980aa08ac6f1884080af01d403980711452016485486bd045a22841e480571b42361c4fc81e30e22393c1ad90ea9c9f1af407a8cbd13e9361e35e80f51ec227d202cc6bd01ea443c4fa40578d7a08b43b2889d0d7a02148d1405580aa021451886bd01ea27d402b88cd1981015e07a89f50be21af202ac6bd01ea27d402a8a09072a17c488240558d7a08b40428a31119a228444e876500ea01cc03890a90d52015c02a8059086e0fec18c83ab0406361c4fc8deb144235dc4ca879a9b0f1af407a89f50126023c0398397233e098235eca2d1b0e1af2721c5dd1ccd34be0e181fe8d7b34bc51686bd1431370e140875c9a5f28b40428d2f1461301e2c68c069b37005c0684d6b87fe366a1c1c421118903d650c8a0d0bca03d451483831442370c5168d6b0e0a21246a74dc3810a28c46ef8dfd0e7239726b1c093011e01cc39f8dc299db0e3463a40f587062884381808514621aa407a8d63145a233444e8e431b2a33b45044e438eca0e0c510868300e601c403a90a9109637ac5f186b113f2075463a8e430126023c39f825a9c87125c1c18095011e01cc03a82270492006c43d85eb099613ca676ca190352021451886a901ea23344508e4307920f9c5028ced1401390e466835b10fa393c504837d1c85393e039807100ea0fc45008361215136564688c8a9ac70e0c5108a190bd236421c1ca191ac628b46ca872b0e4627e451483831b1936566b18a2d010a28c407c86a9143235ac8d487c51f19358e0428a311c9e358c6ca8a009c9f0c0c39386a90456025404780591c9e13cc36184a89ac738745088d631402373c6af4e4f941a3874508857b143217945008dcf01ba393a8d4c22b012a023c02c86f518da12ec2f984a909f14016182835692b7234421547bb92b61eea7c6cd8d1451358e6b18a009b831d9c3f94d639ac602145188d950456081c6778a29143203745088a0d1c3a17946e08a2c9ac702145188d951ac5393e25584c10b6e28426cac36706d60dbc50489f9229628b26b1cdcf040e286450685e51ac636545164d63941a08ac70e872714221bec2bd8d629b9f218442a91a9142136561158085146233bc5148a191b1b17a46e04d438e1e210c6e74cef8f8a33ba042c07500e601c46a190a91b1a28b44278a191f1a27d435e8d431b1a28b40428a090d52015c380871313f20e448d68d949a8736345168a19141a178c0428a090d5203d442788431a86228c5144d8d941a363451080851412236c61989f900ea01cc0388e81215222a404980911c9e11cc23a83e10869393e0f1884906b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x330602a802922ca228c4d78aa70efa476c7f98ab31a121f5c462807d0102230c331878b23c214fc2bb8aa119821e0c0bc889b0eca3cb45588d33107a1d8c69291d11c2a17ac8bd84f09e5b209440e88669a1301540149165114626bc8ed8ff315661df43c18aa902f21e2c44d8765105a342446288c3033e0cec2ae8a111f9a1a74699834715622ccc735c1d51cd5342602a802922ca228c4d78aa1154e476c7f98ab30efa47743c18aa502ea05e43c5889b0faa1f3c19d8aab1a122a8c32f88c703363b045588d330bd620fc2e64e15955220b41a48f9b03aa3cb47358ab09a132aac66086311c2a066c6844e1595563304463819d1a132a1c70a8a391a123d747cd4e15905e2f02451c055005245948ed861f105e207444f83f7207a0f9c2988ff315422a9c55988a3198238548f286a3118e23144a285650fae00444848548a3cb1d843ad82cf0505385602a88a30052227c1f3916523b63fcc559903d0a621a943b0875b059e1f5419d88c71f52197c73f4d09903a0e3c1c58d09150d228e02a8029113e0f9c8b291db1fe62acc1fb8aa7154240f429883f1153e05ec1e4861f07fa31d48f382d50faa1f3c8ee8aab0676066c0cb8a8711461a9418a876104563854660c5d50bc617945588cc114713856417881d0b4602d41a2835b1c2a28e41c7838b1a132ac45928a54914720bc40e91e10ec220ec41e86a3128a02cc05a80c7147217942d1433b80aa004c0088015128900a602a916523b60e84815889111460fdc81e817b113614c45658aeb00522bd419d91e723ba31d43e78ec115dd31d63ad91e50ebd0cee81588c5112240ac4ca8aef07421efc76091dc805301548b291db074240ac44888a307ee05ec44d83f1157240f42988aeb105e479c01488c7132a2314317856515de1f5c35d865f15b62a3c4f689dd14ba3d84520402995720e84014833b0ec21d6c167822d0b7e47843e7822b002e2bbc54789ed14ba0e3412b834510fe047c684433b80aa0e8441d883d0d4a1a8c34e893315de47843af82d50faa00440cd8197151e02cc4f6833b18ea29728f3c0550f7e3f143af88c523cb1a948f0c2cd0505228e02a889122ca476c80d8aeb15960e8444f877d23ba05e45ff8aed0f162a3c4518af523c2478e63a8f9aa3c322441c4838f071a2ae45208a5d23bf0ffc89448a3904a20742f188a2a3bb2abc4488af2a3b70154314862b207a406a8b2c05522ca22728ecc05507ce406c45081790685475e02a88db01f5475602a878d1e2a31122a4c83d107606742a451d38da21b6427c869b008e07f28e8c55b0916146a8e7c7290ded2fde3958bf6a39b1f6c46551cb8e0a178c6564fcf832a3f3a8e2c19f2389472638c86f6a38f1c7437b51c5832e185a8e1c147078947063828a7ca37f1ebc53f51bd8e7a36d28ddc36f14d946e65028a7e96cb21545b24daf808e17ca0c2c5fd0bf206146d751b78f96230a174c2e9102946d62128423215146ce077807684a701541298048a34f0e5c7a251a381ba28d28c4c0e900ed461e4808a6ea21706947f151058af6175c2d9510384360972876c411117143ae3d78b80a1bb18bc6ea50c18af60e545368df3146942d6537830d14d942ae298851ca06f175c3188674a05b2aa40f18a54a03b0d741b88a529fcf066c2154fd58c3a18540b781509f9f02a40a84ded80aa231c6f688c2991301540088c889f171a0c7c54fbb8d0637327d5ca81216a29f27c5c6df0e0e1c0c5334f6d8e061b7a77dc0eb01a204b275fc5530a5a15da75cc49b1cf125c605f837312e13ade0da81b702e2011c0944ead8af64472747c89122393a063418dbc9cfb224441c4e6f8cba1f544614e6d8fae2312731c2d50fc1393e447883894630d745184e1d86c24452708c4cb1bdf13d427b8535095137b60cd8b589b9f011c1304db5808e097a6cec2d300b3015402c4d4b9096352a69cc2291a710cb61bb832c9b0f1d9c8764d0b886e342a0ebc31f03ad35f642b8cf497970d9c5e54d6386c228c2510c76f1441283642b8a0c8fbf01540b580668fbb1f7404087de830309940c04d4b86e237ba69cc8a91201269601289a4935b00944d64d2d806e440a685c85922151dee3bd8efa83af22a40eb4cf5910e39ba678c5e91c0932864458fba979721645e54c6b909643aa147c843051d317642690c098730de46964c2990c23e2a5c9c99b206d2dce4458b7296bf216c6504a3190c23ae2516c84719a128a61b88db4944b1c446f64a21909639f250ec84d1a71286642690aa93b31c1c4ec447f88fe4072508c5651f9d28363458d9c941320ec6854a058f5e4622494c8591251280642c8974803f211400f499d909626720c5c08d0315191e44486468c97213432549f98d423f524fac88b1cd925b635291868b7f0b2c816422d839e2e4a115c1c31f55025605490dc812701540098011002a2562048c82b10363afa047c0550026004400a89b880eb33d4038407380aa1f645db805f0df501c602a8011002a004c779405f80aa31aa02cc0131fcd01564b6843700ea01cc03885bf2152015450e80590e661cdc397871d145a3fec5148b5f1441016650c896d00b228b403a807300e216fc854884714020d747314059940225b42df8055143a08ac7478a2901220754369805f13ea17c4882839713f20b8c02c8a210e163ada02cc05f13ea) (ReplayFast.packedGroup 6 0x1d1e42a8a5306fe2a4442a8cd315321c543a38a8aa577442c22452b98d2a1c7c37b42db82660b6a940c4c12501334e4278855153a214c42887c519a62a2446b8c71118a49b4211914499a7213c42a8a9d10a64afc669865f0cba4af402f898c99a74afc4278855153a21443e28cd325721a8495d52c785a2088295dc22105a2232a95cc85510a6213c54e885125531f1484a4cd390aa21444278a9d25724afc95d88530f8a1c9410d92a919a64b0c95586f4a5534afc428821b043a1c9495c92bb10a601649478cdb10764aa295cd2bf10aa4ae4549885110a6213c54e871314a6087495e8eb2a58b349427952bd8cbe4af2961c6a10d3e26d295fc85510a2213c54e87c5257e4b0639186fca57f214c2608850a57710dc4278855153a21443e2885306b60dd41bf838114da294c39292bb0dee1bf441d883d0d424aac06380eb01660d0c0b68eb30cbe17040da8126a57721541bf8a5306ea29b421b8381109e2a744298851043a086c95d883b107a1a7c37889b5018e03ac05985d303324af632e8058a57721541bf8a5310a2086c10e872510a6213c54e87c50dea4a3c32f8eb299a716440778cd30b994ae64298851109e215454e87c5057148fe34a923ea56f434456f4f519ea21b4a95aca5f0e2a2bfa959cc0311420fd461a498d8f9a2632958ca47210a2bea957c72b244507460e88f76a55b421452352238fb2488a955c4c7007d4aa666985caa54f131c37f52a59f8e147a951c2c710294a863b38f0ca53f004400a8962a53b4a1437f529b8b22163c4b152998fa61f4464452978f8e1f2464452958f8a2632949c0bd1fc54a4628c91e4a51f131c264928d802200fa945c0150022004c4e0528982f20332943c7d511954a16350869f00754a0e15182faa5031cac37e527f897e1bfa93ec7d90fb632227f5cfeb0b1e174a93dc5e31b5549e658a8a6b150a3a1c5865277862e0c544b152758af6216441c527395da2b3c5828adf0afa16c2795c53f11b649cc238846d02ea0e5403382a11e560f0a939c53f054e019c0b78fd307820b0c18c82fb0efa0a12938c39308da11bc178817500cd49be3af875b03a20a0a7c7c7b51f1d49b621288c4a4cf226c933526b81960d0a934c3e71926499e1a180cb18f949967178af8901b203440482ae87db0fbc1f68066a4c7185c30a81470a22019a930c83b0ec627c42df525f8b2616544ac525d91be386292dc58313b93de61f48f7890a3214442a8a9487030e0451d8369146d0e061c0836f151149665738a4d15ea2a6c580863113b9495e447888d154940de3109036a4ab0a7c14352538e4e063a928c1ed0da9493e0f58340a49b228444e924b8f2640f2924c04909e109f613e8012a48f20fc0f783f7068d49163ed88c4a4870f140cb8152a4830f7c1ee8066a47f1c7403a523d914a48ee1f583e900cd48e6450889d246f0fac61a523589fa23f2919c8cf22d548c641d87d91196158437f522f86ca0c3c1048b5ea3c30eec8f0522d86b60d147fc522ba45629843868b04a4571c143898a62a31b2c043108af480ab01548c6517180aa45c28bdc05522f5460602a9180a30b01548c2517780aa45da8b5c05522d5460e02a91828a4f0154293400b80aa002a81ec055207930d602a8c348f0b01543c2501b80aa406a622c05518893c0602a8f00a053015481440fb80aa03ea682c0551a093f4602a8fd08eff01543bf4bb380aa2eca7e2c0551f89004e02a801280230154008401580aa00527f5c0551fd5275602a89d4991f01546474c7d80aa31f260ac0551829346602a8d1897bb01545ee4bb980aa2ee25dac05517692ede02a8bb696fb01545be404980aa01225acc05516b1019e02a8066935f01544d7496980aa25a2914c3c5077e3bfe0cb8efea44f15fc2c08baa991b2144646522591a23cc2911c4bf0df9488602a805900220054009803f0df933be3e28cef0dea12fc02f521f8efa1d7a90ec84706ea2d6a90dc2a904054866350869f1321485e34c869b1321485602a903d113e484e15583469fff015400a8ffe9b47015432c865b1b45483e02a920f0cbe1974008521191ce23a41848a28a41f015432f865d00263fac4c8520d80aa07e487786d50a7a4602905cb1f08162b0a904ca91041e2bea903c59101e10f9602a83e4a40b0ab41558348a407032c1c38f9aa403015439384f309de17c402451ff87fa232a8fec055135e1d728fdc5cb0ba617b407851f980aa164c0338bb50a1a18528fbc05507d60fa41d78067176a144430c509b80aa005484d51f580aa40f48f9c78d1e2947c62af91ef8b1a1874603861523db05bc7e74b7590a22dd28f5ca9515222a6c7608a98a3d3028407851e7884e0efc16788ca9efb067c7be4e2d8e0e1a0c4258e2ca3bb20f437d8fa123b30b4c110505b8032005c254806504053cb60ea82329a13215c45b4cc1905e228e31d8bc0805301548b288a30f06226c4d7878b02de05e4014831323b20f141a3874f0e960a040ea81ff1a660e141c5823d04a2142c3be87830eca330437b8b32998320b4412881d0d662c2c55e8d35148900a602a802922ca476c451877d23ba1e0c55489af02f2226c3b2882d103a330418a834703aa07ac82d8a54998300a48b291db1fe62acc451877d23ba1e0c5548d09010201f43eb88c511860b443318cc10e062aac70ac4c11acd)) (q (ReplayFast.packedGroup 6 0x4dd646e8814a63f01f469283af26be186c30a933b09ce0204268931ea6e721244228b0aa6e34dc4445888715594dc6559888f16354dbe459936d961a2c6c58f8d6f16414da63a3936916414c7e33485cf263e3f3a9b5c7471626215c5904f3b96423cec542533581464cd294ec5cf01524a729b4c85915cd4d9e56f911514894d9618693638af63bc29b0c0a9012a4cd4096535f8b26165403c535d8e8e42ca932d265159d4d6e9a18a9d10be2c529acc1ef055d4d5e4598b209e771d1c5868b1f1e762a7281ac84b0d6d3f0e3a3885b15350ebe81a8fc3075e1a6c3668eaf26ae004c0a6819f0c322eec140875d0e3a1cbc3f2535786320b449a8c27b03a53abe213842900250ebe7e18319206a006c2548d2500ca4b940cf801300be09ec1d7873f19264d4475743af833e004c213841d04f6017c18c8c9326a2074c102873d075e19a29aad12714994d4e1c08868875f163430d88e1075e229a9a8c83b25c52e263a38b0d158e2c7c5c48a9ca69b22cc9a6534f963a2c2c5348d8716314d365868b1b0d0a1ada9a5cb05140a2c1a9a4cb111b0e2c3a99fcad315162b3c56a8ad114b21e845c0533794d624b45634fc38036005c99b883b0d7e12a469280631f86185299bd03509a213a42738701267e1b3438e8737094e1ccc99b8bbb268a004c0cf93450026065c0cd85d10c2e4d24991842ca61322cc45892f90f4a4c229a4c83f268a004c0c8819b07fa109411281d304ee019c452903d02ee4d1e83981251f933f24423884d15ad3f265948fc8995f2ac45508caf14714d1616a82cd0eb94cde99b9345033e004c02f82cd03a620fc98f861aa68b18640a0801300be0b340e9883f0c294cfe81a801b0952349499c8063002e054430c933f0c361634334534390ae216c54a5341a5a22b62989d31316414cfe00b8151267b186499dc8bf11394cde99b9339833e065c30c5337802e004c02f8151059a186c41f81d2a66b05ac0a85333908e2402997c74710cd4c5605686fea06b40d4040807f262a1424997932308614cc65318aab157e3fdc53e532f980610aa996c129025605c406852ad95f62aac55f92ad14f94cae3a3931715cd4ca65578ac315022bfc8428a4aa64f2b542bd8ae4a64b2b4c3458ad0a413482452f53198b1a172a98ad035262a01fc04093190862129c991cbdd11494c86551857b15414c7e0b688a4a63b163498dc4e709a2172a98cd3150d9a1a6c81a808100fe005c32c93010c2a054441f806109a2138c38e87370ace1f5414392e6a62f1d1c42e8b12a62b40d4040807f0036005c2548d2500c60544980843488a72294229889ca603196430c4f05a6023c145745313963228145894b2f965e2c6296fcb070f5e2c1281ad0350e7240d439792dea6233fec437530d9ff6007a96fd03500361c042548d2500ca25b4391873d25c620ec2c692df261a324c102530d914a2ca418c83ad03a6081c9868f05164e4c3e58c8d8516254b7e32c87cb25bd4c365908b0d0e8e3712927c38d249d4c2e1c68340a5eb4bd456f530995f618ec57052f9963e2b9431d8afea06b4be43999034a60f2c5457d8ae11cca2c3a97fcb1f1622361458b52e7844a074a81ad2f925ce0c6400d83fd092e1c042548d2500ca14d44b684e709d21344393873f0fba4bfc31792e310763d2c64988a5040a0f241d681d3040e40d49839309160e361458253099e1e2b445318b0f14fa21346c34f0590ae3c12983cb11162e1ebc6845035963e29ac5869035150a352c56353059aea2c1c3458b04a6072c0c56c85d715d14c0642e8f04a5ff25b43ee856698731d1c61c52fd95ce18ec58052fb85e20aba97cd2e725ef229444e83e111c14bd631d8af8a5c74b8c30d52f386820d1c1c580cca5e31a848d652ef959e2b4c56a8d6f15ad4bb65738adf15ca35bc57152e78cb24b9a975d2eb25da28f42ef8acca5db175c2ed8a42a5d72b7456485e5147d4ba6974886110be2b82974ca8d10ba2a52973d2e50a1248f2972c61925c70ebc4524fc99f922a6c5268d6315cd4b863a38a9b10c22b9a96ed2dd15054b7e254853509a2159a96ec74714da2a0453d8b3516ad4b6e1f58066a5b30d8c8a252d797560d4a8e1c3e523854b560ca80a901ed4b4e18d83c69cc31d1c73052d18bc62c0a6e5c5931b954b3e0fc838506914a7e009929ea59b0bdc392825e9b4f0c4c6d352cb90921ac281ac765161a3494254875b0a6a2c6c27b87672069353e4218d4e90ab49dc1a3474790aa1d1a964cd310b3e15f456d52c3894213cc2968494a4d7019c1f6926aa2c307ac88148538a6225b2428c7cf1195213e4208315062e00fa3a3c853109e2a7442891610e8d3fae41e83449b1b1a5437a86ff0e3e0882669cff910dd1d1e548885519a62a643a3884f153a214c42884c125921cac7f586fd057231b495e8a9310764b0c2e980eb146e0e046c64feb90a2214c42a84c10e8e213c54e87d9228a197c96592c310a6214442a84c10e8e213c54e87d9228a197c96592c91512334c54c8bf7043626d47f580ed146e0e049668d8d15254b364278855153a1d1c428885309823fac06a8a8b0bc6128c743897114d94b2e2c880ef0ba54b2642a8a8b0bc6334c54c8a8914a61c5467952bf83ea0d223a3c855109e2a7442988510fb61d1c10e92808e8f213c42a8a9d10a2214c3a391611511) (ReplayFast.packedGroup 6 0x4dac58c8a6916262c7499e8a9aa81b14ec8c2800b27b3115c47053d5976a0fa48144b47875e345439787370e3a13a436686bf09ce0bd43808fc9168d2ec63cf8ddc87570edc1d582ae968f4ba4213842105fe10a41fe8b291762165430480f7168e0e6c9968bb527b20fa4157827513212d1e41f8b2925d214ec1f293f1078a019c13a8b4713212ec6213842105fe2ed41f48bb1055d3f2632a931c85eb0ebc17a86bf1f924d14a06873327a9503600d92e31422067c00a53d5a7aa3f2417a86bf268a0ebca0686070eb61c74397934d0fc950361d793d51f920bd435f93450e3a1cbca06940f8c061d6c2b287e4a81b1afc38084e709a21c7439b936b086a066c2e8940127d54f567e482f50d7e0ebca03873327a9502e5438a5506be4262a04c8d518c9501e30188c10eb550161a08349062e03329eac3af1f924f54971c59325c54f5698e8fc905ea1afc36683af0a761c0427384e90e3a1cdc3979405268a4f749958b2907fa0e6c2158fe7032204ac9ea93d927bf4f7c56b5405a80a20fc30393f10eb61d8403388bd053e2ffaa02c8411f520c5c4de8959132225244da884528070db4646540190823ea418b8076a5c7006428c92e2a7ff236c60a539595662b649ca8a84a7fb2c0c56c93fb950a4fe650e8a4ea68f067c329805f002a0b5437f4fc9a68e067c1d782f50d9a1afc29d870109ce42b4274871d0e6e3f245da842d086a30545ee845b059a0aba9fbc65300254f3e18a83171efd3f260cf860107fa195445f88410c564f740059111279e02ac052839b20e6048c7e453cf87fa03dc1cd9073265a3f229d5c07927554d1e1d793470032164c9e753f395a64fcc56c53f595ae34c457353f3940a2b429f8c17902f60d1a9a6c07f26994fbe55180dd14714fb61f692cea72f0b54461534785ea1b3435f83af0a760ff438084e7215a13a4268871d0e6e1cbc9a3936b176a4c649cb8c1517ba116c22b82af27d60d04166831505154fae59493e527d32b5c9ef939ea7cb4f9448093e7908e211453953e597ae2a829cbd36b26e223840059309272d4f8e2f385d9147d4d1e29d90ad0c3e125c98c932b176a18ac59493dd268e02d45a393e18b422b5a9a3d32b16524d1c2bc8595168e2b5c5588b1916262a6c4c8888f061a3bc492393df909a2a0a9eec8d118294d1e21883fd036a10ac04082cd058e2eec157861d207a3f3c9a353db908a34c29eccbd715aa2b3452c8a3d22522ad29ebc30d1de14f162b2801485eb0bd41d793c50c0646a40cf853b1a2a468400d8a1100294f569ea8ffb1f322b129ead32b10d22ac45348b13216e2a6a9e9c3ed06854a8e16a92a2a7a31a0437f9304a79f121497153839c520542218c07f032e2eec30e42f5875e14ec24b8d2509a2138c68a91a10032164c27384530c3a067c9e782f5086219a49a6c081086910c62e788411a4610b446d902085eb4f3c0cf862f176a4d3400a84310aca194c9c182f526e94d365da870105aa0b1c9e8862f25de4dcc16a82d10dfe4dac16382cd26e20ff42168bdd055e07549a653d1a6ea10b29e7c5930036006445f93c9113d4f362bd8ee0a7971adc9e353c9a07a3ac29e3cacf17ae2c2a9a4ca6326922c129e2c3af1a4a34542c9801925c71874229c16f032e05421d7c453075e4b8c35f93c4a7831f949e0875ca78b19ac1f483eb075a019c2978760a7830edc65853bb87ca0d1a971d2e3075d2d2639c87270fc90ebe22993bb0d7e4d141d7819f094e227499193c0875f114c9dd86bf268a0ebc3808dcb09ce134439b84a70e664f0c5a489bd007626442e889c10bb219ac991903d26212d262ca8b4900214f0e0cb80770b2a185a9ddc453075e4eea9e0c8bf08614efe423884314f54ef6549836f14894eee692933923524eec9bb8615142215948d0806518e94eee6928f87002a186c254883b00ca47928d4c2d51fda31d2229d1a908a64ee645293b787d20fac9dac4a700cd4ece42f933ca76326444de93af888627029d6cb83271e18526e9c5951ba54eae32a8da3002a004459492e117ae26f29d4cfff26774a2c22189bc88a7114c99d53a795662c6c56c8a85162a2ba454e830726c54d969d3936514e94e9e70381d7155a4c845438ef115554d965378a6d14fe29cc9b28a7ca74b174c2e585ef01294e8e3a38fc316414e863f18070a73f2ac45908d3914d142868508a84a73b2aac3d28aaea0af2a3482b8a5aa7370fb41a3533ba67610b29c9c74710d14cee99d9392a7333c14984539795b22b1c5748a8516420dd400f5395909a24029c9c3af2726164c2ca935f00ee10aa9c9c6170c2a065c5dd9391810210aa9c7cbbb090a01ea9c6d02d14dd4e2e5568aa9156235bc55751bfa37e29f29c4ca9d06c62a129becabd20c22c32972c38b068546a68d492e39a4a4b9444e88bf075e4df42c992e2a6fb3494273937d270f186c0a793859efe3e9a6ebc7291bad4e06008801ca6ff0ee4420533d841e2e7a59dcb3b15360d745624b3b966a2cea98fcab506d22a2a8d4cd252672138c1d78497263e4cf4218937f1f0e4ddc30a862f0ca615949c091a927074dc41fe936926dd35b64808aad15522ac46b68aaea70323749ba844f114d4cf6692933926f63e1c99e537f9a4a186c30c859326fb16342ca8fa6a6f719649bcc61526ef164c2ca807a9f0f00540088f870951))) (q (q (ReplayFast.packedGroup 6 0x41cc9958125195e119698884648057104c44e88a527ba1afc17a858d0b2a4b9c0158b8d28be196445d84d11de65192a34cae328cf2f0452454658e021cdc253903d28ca1ba2a2fc8cb216a1862015c41327ba1b3435f82f500561c7439b945f0eb61834465545f8b2a50f4009833b0126023ca2f909aa5cf104c2ca8dad05ea196ca3180771196214403e883f25cd51965949310a5cf1b3435f8737094e4b9c3ab82770c32050403354638cb601f403f88cb0e3a1f82a30c011028a51340334c4f8e8e313a82bcaa3151a2adc1ff9056a8bf27b48b9543d907e3f5c9af53ab84ca285a6b6c6592755300e76388408dd32ac4232ca6916262b144f68a9a8827104c68a86e9107616342ca889d114a12a4692806309ce13a46b6807f00fa50f43ad8c0326d223843f283f108c2119439580d1025a51744808de727ce2a0aa2eccaf14dd300e6b686e910763494a1e876104c6345445283c909a2163417a87010cb62e446018619265604bca1a8ab1158a2a6c18683ff07454dbe9b78a8aa87b1ba42c68413092e1c04a124d6d8dd212a403280631a4a165441d8d151ada1d6c3b0945923c935b63748d251a2a1654254806302a21864317858d0826125c6b686e91a4a34542ca84a900c6054430c889d09a2163441d8413092e1c0432c88bb1de64c14a1e8b0b16322b5c58e876726e61ac2a2dc30d153550f69958b2927171c045934ef380e227e477946e99a2a50f4374536d842a03846964fafa7164d4a374c6e908261c049b684e709d213447d751a3a34629d2a14c0a100753ebe68a84a91a4a018c30a861b278a3f3c3178faf0caa300c0da8125285251265808ae715ae2a6c8868a4ca8532ca49958b26a7174dcc9c1c843159d4dbe1ff8ab4a6db51243744d6da6d24dc49b6936f1ada10449c54f87873e3d6a374cd150dd212a469293829adb2a4c54b8a9b1ade2a62374c6e91a2a104c24b84a91a4a1344977806309ce1cac30d8fcf0b9e4da49b9889d114a23841f88d6c8dd33454a14841305ea19645dd861b09a212a47c3806300ca1cac8aa87db1d8e0c044fc86e8a8b3054413e85650c31515e3ad82cf0ec151561b1837b146d514e5548be715255146555944f93ea2a527dacb3510d13ebe68a84a91a4a018c032861b082a3f3c7da80170b9e3ebc334875f01020a0a7f6c7d71fd951363eb82730eb9512e0a580769723214434e8b91132a196c45d8d670eba0b2c03854498d3a2e4468a84a91a4a01943b0841504fa4792a23c8cb216a1852a22c1f506813ec65858fb11631510e59d92dca8832d1c457542f862a2f4285ac55f1775104e2098d15285e20ec85a8c82a85f104c26884e71a2a36b46418805285d50fe54f840b150d50be68a84a91a4a018c03286150c361054a17543d9a4a1052a1ccab1153627d4590543786da4512a18c6a504fa1d72a17c75b0ebe3ed405486a50506173c0408668a7c71a9413b8760a61f05040a5930f00cd4f1630a94370c354c3e8318076a16b34947d24e07a66a0d1a6e2ce072169104e24b8701278a4dc4a1c883b107e16342ca8d15095234949b4806300ca1c8c39e8bb9082618643178fb326d250ba209cb2926d2054403e8077050e50c4112930f03a607546e28a6908262a6a6e2cdc527c54c3ea1a930ea8772b8c57e9423189950e668a94290952349430d80631f6a1c8c70680af108150de0cc9334a86b2ca45935433895e16caa18d3a3285f2c3499b8b20a85b27d454d542b960229342f28ad69b8b3714a134b35966a2cec53654299a4a1852a13caa9080a2af2989cab1158a10149895423955a101456053c59a2a36b29ddc01102a14e0e30d806327051ba614482d70dd2210217ad3bb09460bd29bfc8b1168f2d1c3d287a1161d2d1e58887af162d0ebe1c4834285eb0bd49dd93c50b2610c42448485168e0ebc39f859326fe2ed47a583e9086650649a38840a6ff164ca11937e992b325403d53bb968e4eec35f86cd21594eee68a83aea68f0c4c9dd4b47968e128c9a35419859a0b1c157534785ea2d1c9a393c5891212142c98761268a2d841dd861d033e4f129a3c3af09ce138ca0c8b470912120c242859305ea125c3808431268e50a49b587dd25da509c20e80150ca6159aa13cbb507d2509aa14d319284b4b8497653478e0250949a393c7a6d24bb65948bafa5de4dcc97693c708862c645d78b1ca84f238444f53478b264d1c2e55425884e005432c87d90acd508e213865900294dfe9bf861ca8432a4c1b18a7aa8332d1c244848505ea0ebc5da9419283f09e43b0541985ea0ebc5da873d0e46138c5a38483090a164c24b843117720fa4a0c870108664dac1fe82cd058e0abc0ea93e316162c8458c8a69162643ac54d53e3a60a4f8c604934aa83b178c52f53e3961a2c0c56c85e31b894f6e56c8ae927c64f6aa0dc567002950662138429002a19643e58566a82f10cc218c19f0861503635f8840a7770c6410053198caa4c629d4c31327752d1e1d782f50e02345435f86cd09a2138c38e87370e5e2d1c9d453c1a68a09e43ae87610a2e1f929d4cd15281a4f0441f858d0b2a1824303860127524d144b6875b00f61f929d4d36b0fba159c5da83e920520f1447082cd04ea107c9d453c1a8224d14a0793c10a2e1d841dd861ca7834d149e0541583363222a08d36b2822504e9f39038a823) (ReplayFast.packedGroup 6 0x2e4696e873d00562e448b494c3021a1c04452936b092e0f241f090e8a887510c53150e9a8f243a2a21c7af14c94b7601592f722d336b4015825108ca051c0a694590632005ca618b91021a0bd438084e709d2134498c932b288e18bc32c801304f645a40da80d125aa4b74a2181252892379c43454c384a200ac35f91ad28b1530630a86170a5e52fe0a38066a96f2a5c2058ac0a8b300ac12893ad0bee374c4c88747021a257c89a884719ad4d460a683c6a60f0944015930724c53bce18d884097231c8c5c84d6d8ac2159437f4b918e3a0944015810d0952349426880650e56374c20a8615040a4bdc3808659172220f46b64b9197221a849a886ed1de52e464c8895f00f2253400e874717214c1e1f488a4a4bf09d40e94d73863252ea6b6c841063235b2128c02b021a125c2ca82510e4e4c1c692873f1ae625b492f4d73a60e0434128873f0e721c9c2c6802b092e1c046b98f4b2602517c9a5945914fe38b45325459a67e4d2c4248b4726023c144438d852412516445754b595324344529545f961a29ac7168a84a4bf257c4a6925f1c5a25226b9cd7304a14c1e3998250a6034c1c5885231953a25861828ef084a31634015810d092e1c04a5a8961265622941e483e104a21cf45948b2721d329a456b8b0b1506078c861937321d1094601588a5113a2584a5a8d250b2a20ec128875b0ec242d445d94b684a300ac12892f68483090416b4251892e043441f8595296a16344b0932b005648c43a088a507c212a403180d109ce349441d82f50e024c04a2f8b29036a53040e98251297d53063a0932b0e020924a5fcf4525ba2c9c56b92d995ce317452652319322257c03c894d00f601dc00e8b91a5b22d5a4b0d4b500561c8c97b84a900ca043439582050e461344692859500560bd45c8923112be253400e894921a22582a5eca6916162a0c8688b18a97701e403d80772741482e9058a98a9732afc2058a94a96f0ed430c5231907e20eca2f94b71eb248c49a854b7907e20ec98083c703a6183c37688ca843320fc41d8218a96b4ee401554b185020f1a9a5ca93157a102c9a553b186261a840f5821b26a10436015831305ea1c04a58853b09ce34541f286cd09a21ccc1df8e47068e0d049f8814f0c0a1f7c066810d04ea174497093b0a9670d1c09083408433004c10c9350a963324c015545f829a196ca2f54af83921bfaa56c7471c5d52ae30783c6a9532b8452d8ae321d62a329a4cad114b22b4c8758a8aa6030ed413d945f26024d229a8d35100254d2632d8012a16b25b403d8b498eb6515c3f2402b8056414c68a889d114a236c5a48ef709512d268298d15005622941fc903d0a5e104c1fb889d11b6236443a9499092e1cfc5a48841278a42d47f54b498e4e1cfc612935b107616345a4933f284e21249a494a91941509ea13934aa9535164679ccf3154d529e480947128e652965548a5521a229baa2cd2f90c762b7c52d8d8715c53eb60408fac9c931e945c04b498e4e1ce4a2b8e490eb647943b08595169201fca2c54a38f4a1b92a50c7a51821527e5a38b72a93b29445ce8a6ca9372b0454b8b0f13da2992724d457005e3922612cab3162a309453554998056233444e889f1a2a2ed415486bf2159525e5828a63157e25f453e549194ce2b0c4f08a98a91f298455e89ed152542d60e38f5a8eaf180c46590b50fae1d5c17f82aea9132afc1ff8a94a90315ec2eb8ee0a0a71ccc0154fdf94b22ad47e4c9ed151533ce8298a5e994f0d1c1a0838f0199104e41f861b082a3b1a015c70108261afc366802b09ce134438e87370e5e33cca47936b28ee4dac3158bb50a76002c1fb88e1194e16349e7949106820d6c1c380cd0142174432986570c060044a2b886f0c5e32849a04ca796523f7c4228ad115aa29646538a8a99e7104c39b871d0e024f747e4932b165233cc5588b1314d252545624cf3a7ba52246799480a92b278454d549396022c846268ae6a9234f3c9cd4cb7911618ec65b548f96262c8458e87a528b9523641f93cea91721a41bf9480a9132ad42218ab6a90f219ca42cad716023bd4573548394aa2aac5578b25150d520652d844314b151de9f3890128ed4fa67198ac4a6272ee4989533395664ccc542402b882600ac9f488a4a63f4c7c437547f8f4a38caa3ed36b1f6951ee4459061180622ba9f4c7010e3a1cdc253936b207a2f749f49479a7ce42caa3bca55204e29ba968cad925a22f5aa11c8b328461ebca3654638c5e32866509463155951d658f8b21162a29ac5928a9ca8e72abc0eb8a80a8e32ab40eb8a7ea8df02a401d5025a04a2aca60fc58d183d51b65558405157d51960ce9464a8d74bf45905465832a186283bd07715b1518e6ea8aaea8bb5174558416982d23b1aa2ecbe7153500be28b802ea62309cc973c2e7055d329e1b68ca6805b145c016508f954e18ec5514caf950a0dd45634c03a11e2b0a116c16d1d8d00ae20986bf05ea22946d6802b045a518c232816d1805119630b861b0cb22eea116c02b0826229444e93dd0d7e0bd45bd8caf0cb6195445d84d1108250c43ad875d172214bc14f822d207a019c03c817702e602ac995870109ce13a439b812516521194a2e4caf80562dec20988a527ba1afc17a861710a218540b6852f1f9e019c81e944d2776063438084e709d21cdc98d8b291e72)) (q (ReplayFast.packedGroup 6 0x2d2417f828b28be40f415781d5101a3ebc424934915b13ebe40693050d6d2036a138b0c89c71804086853b0d7e12a42c9824126361ce49e6873f1a4a18743158bb509d2139c8d0861f092e0fa4a0f814d113e06d496a8875108204ac189934e84831afc692810d0a7612a42c986010c3a2ed4315801b003213a427391a109a2187c17a84970e02090498c932b1652138c7e7815100fa06340118741101a2e5414f829b053a227c468938320a6089c12b838b290a4cac7d75053a6562ca40688125164e2b5c96c8a82901b4cac5d744e38e020fa4a0f8d99175d090635f8d25021a14ec25485930c021874315801909ce468426884970e024dac12085cb02a22ca403f84e316922eba271c6bf1a4a043429d84a90b26180430e80190c5609040a8807d09a2139c2e58bb52342187c2718b95053e5352271c73d16524dac9c184a90036125c38093050516138c005903d101a07549e544e396524dac9f293f484831afc692810d0a7612a42c986010c3a2ed427191a109a20bd41f4941f029a414c3a087dd0ace00541728240a0a71afc692810d0a7612a42c986010c3a05345da83e909c6134417a873d113e20149c793468d7f1afc2519052a81b3ef481252e7955a2acc5558a9f1ab62a1a3abca5b15c22b8c546820f1dd51afe973872f0d9a1afc08682f5176a4f741f48737281a1d5ca0f540d85ea04345da94a70c022d84305940ca94f20fc30490f2a81b4b9c251872f0c020bd430e814f281a0c64465807b293301e43f053638e8e2c4c42f8a9aa5cf1ccc973533b959a2bf49b18a90a63b0f941898ca6a5cf1cbc36686bf0c02043429d82f526d62ed431583e92052238497384d109c6128c8cd87dd2932128c3808e5b263a4ceaa4cc5670c0e182c5b0533ba6760534a688076a6773ffc009933aa83729641078a8aa75f4ea4189829d2961466ea0f82790c16145ca6890f323360f0a9c7c27128354b4601f803b0ba12d8630e94d121e60c6c9c749e195ba29e462e8a428c030ba408686050c061804317853b05ea1c045b089e10caa194c32b84e709a21ccc39f87270b9e46846448b49275e4f34968533da6b64cf29d7cba717694cfe56a8a81109a51ca968d35b25a24cfc99ecb1514d62c6c99e8a9ca67f4dc4a6452d194ce2c4454c820f25fd35be92083c293c30ba408686010a7627845da88cd113e0fa4a4c8019003612249e44b9194b22b4c56790d114e527865b082e9021a181430f82f5092e1c045da862b1ade3eb400c848925a2139c274873f0e4e3c14a0793af279a4c045c8933f158e29ac55989e115394cfea13933f290252a2a2fd395294e4f6e6f38a73109229ea9e6c8db1a094ebe1f48c471e96227c0688fa310ea04a49a7d2eb2602517c9a5933f279a52a2977c47110ea11aa6b7c10d0c0a0bd46b752d18e660ba26b7c02b29a243cc18d8fa696c31ce4174cb6125a219549d782e9092e1c0425193831f621cac9a792ef0e8e35ba7d8d2ef27064dac7d88d6f9c5e2be457f8d6f15f94b469708b2905d22d8424b8701175e128c9d742e996c20ba417a810d0c0a2ed49d793db299a2e9c9b8862f0e021c8c9b58bb929ae4dac9b8862f28464dac96854d7a8462c82a43c70125a12e9e1f48ba6a7b70ba408693af0c3e4f6a174c10d176a4ebc32c865b119e138c00a87cd05d14f6e59484970e024da42519383290d2d869d7848900360434301862f0c3e0bd43808b61172a00b4a2b879d299a005432d819329a6479414f829b29aa2d24767872b27062ca49b4861f092e4fac005935791c211ac1ad9356a7074dcc9c18ad6a6af21a49fa4ecfa6d2125c3808bff0e3e23849f5846b06b60e1c9ed8ecf26ad4f6e9ed8b20a6af4da44348ab11536222c2089356a9ab3e9444f54d384f22ed29d7c10d0c0a180417a87010056139c68a8bb5281a534418d89bd13223dfc97093aea9a30c6413a83c6821b043400c8593090a12241d9c8a50c36105442083b31719533e23884031189533632986570029532e2b287e2a9934d6c9c254c79e124e12a62c3bf058611b2973d24125ce019a177c2ef08e1381e5c68e06a98738bc52f4d5f9516357c51e5423a84622baa60ca7303c629627d8cb1916162c743b38fb0a8fb4f9ca3e5347a68e2032a58c3e5077d51662508066a68f4d1c1df538787ba4b9a9c2c8b3076a375490552e784e24b9a983ca9b08162b1296ecabd18b22a4a120c27104820aba5a0cb4112bf0da41b68a56902b08846b646118aae159440a43b59582316454b402f8b26105401794570029094657f8ae515aa2a648868a4a821b094401588a5021a0fa4a60410d914a18444af82510056043417a862f0bee374c30d8415028e0ecc1da8f4b07d22274466887310ea2364420940d270a2f440e687dd25ba194c00982d70e7e0c0296ed35b092e03dc06884e90e7e04a4980945f168e4cfc45788871cbd43a64698e2a9cbf2a5c571912714912e4657e8b0324123612308d307114a257c128802b05ea18441f583e9113a019c46688730a5e4e1a4afc8a505ea00ac5c890e90c224b74128810d0e02257a308c96d0c2245a24afd4591cbe374c4c8895f145a26d272fc83d0c22397aa2ccd2528913d0e18c8f42a3370c6c1d880792335409e813895ea5bb2e4496e866aa893186ca23c3b50ec14b769db802aa2d30c64a5850e9a60e) (q (ReplayFast.packedGroup 6 0x1ec28e529180361a8c94854c383d209dc1574d77818e35da9f4c51112d94c4e8e185110ec1470e18991c300cd46c641d8607283d335e0fa82ae901340f44504805900a1e545da877d1012335c8b59312900b0a2c66b8b13100a2c643d78b0b29ca29a2402cbb919ae4dac58994e7158a536466b802b27d220145418a69158a2c4c9b58a9b260e46c2402d03d1ef6227c5da880504f2418c5ca94c2a9cf2ee4317946b0b1a00ac9a48a69158a539ca4a8ab0a9cf498c1f482791b7226447a1831920c60f140a68f48a9cb2e0454d4bb38d4a0c645d947b78f6e12c436f54e1883a107c7d754d9a0c22ac2a61cdb913214d6613b9358a6931a8c28c9348a8fb010c11c54778112022c224509b8022426aa08c5450dbd4fa63be85110aea18a42a052dba7d23de496d4f7ba07a229266bd36b0e023dec145938326d6504466b836d151550469b5870128220db47178a90a7574eaca09ca0b0bc6285aa08c28b27064dac66b53e987820efc0a39332a1cb222c8724d178d46345a999c27900cd1b8e01b80350dc5498e5da92629c4f14442a042418e02125c71382409a5f0a7469750b387ae111a191c0c107ae0c8a7bdd4c314b12e7655587af1559138e38090b285170a2c590942526d63dec5ce86970f06138c36b93d9266607dc0f68bb523ca4f7e2889322973b1cdc1458f7b153a2c5458d868b17722c7c3cf936b0e022e745354f7b85162c8458a9425158e1cbc58f8f7b0d2e1e0c27186d727b24f7a7bdc73705161cbc58f8b1516361e7c563870114d60b8c9f48f7b0e5e504a9f4c28b158e1cbc58f8b21162a4f7e90e8a84a7b35384a6c428ba84a4dac39793d905161a5c3c186d728222c4c58e8ab10f4a4f7c0f681f723ca2ed4288932327d14f7e558947729ca4f7c4805477a7d22ac2a08d42505161e0c34b86d727b21c04a0881f903da07dc8f28bb50a224c8ca3e5411a84a0a2c3c186970dae1cbc9ec936b0e025044a3b94e587e253660fd8bb50cd550463c194d905522ed4a0854e39a5a1b7aa70c2a90f061a5c0f9903d0a224792a6fd3e726b953760319322a9b707eca31cbb51149504ea6c903d0c525046470889c99032a84233ce3315690a2e3978b4727b2517439793d9284a4daca08828b03f2320461a87970c56119c9f6838502d6460441f94630c2d32060fc86d7107a504c1c28c80a8272d1ca0954d991c240a2145d4110e5e4f64a12936b0e020a2c61a86cb07f2535c434884525ce2a82a6bc35b29a23f82973cb4717ce47ac5454467968e4b9a145cb4726d60a2c45283f125cd0a2e9b58629176a40f40fd90290dae238441d883d0d321a6c9cd83410ffe119c05182af0516020428e94630c39504639b9410a8274dac973cb7325cd50469b5870128254f6639784e3186a1e5c365814707d640a4a08918527b2311aa08c73709c61cbc3c18701282153561fe8a04a9a3032c1a454c98d1a1b7aa58c5d309b61732a42ca7906c62a42789cf1314e551d62ca8840a16f10441b690b6a2e745cc74889b4a84f051430b41838312060c08254258d9209029f5d2630c3220fc3a883c4a7cb1e948ce53d5916622bc90587a529710f761ee82a1077d4f2e4b08a9aa78f2c74865d0cb16414c1e9838b20941b28349bd53578cb246da85ac3b90a261872271c02b09c61a5c36b91a1204e4f1c9ab919b176a19ac1f580670a22374c85a519b8d2e0aa49e0919b0cd54f1e34b8731100a4e3e4f2875ca04f4f5444e44e38e6e138c3978b2115b22114a3a44e38e5e4dac5a384e3107a409c58c9217029e4bdc5da90f307fa3b42813c73709c61b0434d8699107a1cbc9b5870125ee2ed41f4902911c2504c3ff8ca5029e115c87944e38e5e00ac36b938f204e00ac36b91a10e5e1f744f292f7176a0aa40f890291b7223842718990a04f00ac36b872f204e4e3e0fb938ea04f00ac36b872f0e02409c0f8938f976a4bda813c6d7234227943ee936b03fa0aa48148db911c24f9c27190271291138e4f281fd055236e42c98b6d09c6107c20e80149b730c6c6dc51a1992607ec5da44e383fa0a8c4f284e3029a46829abc593269f146424a875b0ac62d2217ac4ab05e94d2625c8494a68f164c30b8615028e143403352d989563912935c62f2881468611182d700292db65b6807aa0a700ac36b44e393ca138c0fe4fff870e49aa7d7c0111ffd3b3e9a2894697532c849b5948685df10741774a0d8a2601ea406c51300291afe72383c5059a0a12300ca051631138e15483c285ff1a6434d803a85eb2c4c5068b18821b0e247ad402b84821c9c1208601021a0bd424b87010056214401182ff1a2a164c98d94248537164c00a814d0c3900ae120810d0a761afc39587232706138c01584830c56164c30084850c3a3f3c00c8151183e2ca49b4818d176a187c17a84970e022ebc9f58b95001640f414d93568d7f043412084e30056120c31585930c02121430e8fcf0032054460f8b2926d2063403e807f00362ed429d861f05ea1c0438c871f27d6002c81e88e11b1a1e743f18b95053611ac767835b10de51aa271c10d176a0904300853b05ea125c38094a705fe134469291a1283e139c39185cb278d0bfe38e82418c020bd41208ba904824f34300810d0a761afc254859326361cfc39c8d250c3a18ac5da801b0032468424b87011e0a138c0a8807f00fa) (ReplayFast.packedGroup 6 0x38be4678e2ea82b1f3446254058c7a2eaa5b1cb6315354fae00980151299423632a93ea90cf0a2c84693830e8e1c049328866a7d7163468b94b126ae008c3e69414a7774eec00a8db08ffb230c3fe8daca4cb175459493190b1a19546f685cca3c319540cd94b0a11b233c1454ed3872211ca72cc427176601e2717c7bf118500be3518519005d389e41d814f1da636e2271c74709c5345e32a88c299eb460461bc34701960e7a5d4c5931a2d28862148eaf002a00444de480581d600ea336c5f309e113ae45f91e10c390aee32a85ed25a203aca58428b83162ea2120c0bb1359062e145938326d60a2c0c58b0b0e0249920c5c8051c5e2c742758b190482293472c8a8316264dac3808ad719ea2c043b388870f4a28ac4f589a717c6288478788b10fe2077415d908d031513ae7178b13100a2c741208a4d1cb22a0c9b58701160213ac4d7878b0c56501402a8ad702b21d943d28a2b13d630dc558866d0b0231ce3418e268cdb4c443f8866d143930de2f2814727d618bc54d8c371fe22b9a61bc58d186e186ca708c72a80b2c744708ac52a224bf64d7862b236325a445044eb9c5e2c4c4028b1d0f4a4dac8d892f7156213ac97e4e2797c626b435844eb900a46c4a2e92f729ba163401588a517ba1444713861b09ae13aca02545d900a38bc58e8b1326d62384562889f2a1e54428d8ce2f00562c4c4028b1d0f4a0a2c3a0951b2362517297ed2fd2621546e4028e2f163a2c4c9b588e1158a0bd4a8848f991f224e2a8cc5e90bce2b32a8bc58d0c2e52c40548b8caa2b3afc2bb85590eb54b9e53c85e91469446613c8db885eb18a491d889e84830a2c402874126d6011c97383911c5e2c4c58e87a522322c64a72862f28d616342f682f5153628145f383fd15620f84a8982410c29544e5da889505e211b2a72c88728810bd6a72802b100a38bc88c8b1916260a2c3a0804726d61c042c685ed19ea18bc30a8ebf05ea13c2a72c8051c5e2c7488c8b1916260a2c3a092e7072218a45da8bdd05e21d9c023870117c607541578257269f0b2c0e48226a23338bc5898805163a28ac4d3936b22324bf4573934f0baa2b5c2bd85b1095e12c454d905f17863c3a9a7d2e71c5e2c4c3419119269e26bc0d8862b0f1601543b28ae7051620143a092fd163a1e941c8804726d61c04096812b115e05ac417888b15ae2ca42d88ab1259612ac9f5849709e2155c0ce8668a69f0a2c402874125fa2c4c58e87a526d600ac9888ab125ee46c61f08bb505e246c4a7286a3269d4c4644588aea2330a2c402874125ce0e44023858d0bda446414588050bda16347178b130e824b9c1c8804700564c44a89880505161d049738e2f162600ac98888a484833afc12053118b1a4d2458e87a50c522ed45ee82f129ca5172717d36b262238ba88cc789135e18ac0d8812d025605ac61b91189c5f2bec3808e2eaa270f845ee83f50a22186c9e28fcf025150167e785cea23315dc30d86171a4a4462988c8051cb24dac3808d9110d23c4c2f18a7906c647aa973d2e7280a20149b592e716262c74562931111c254444b4950eaa231e94a85550fa4765436314889ca6232014470889f135e18ac45052e79cb24dac711c7011f69090638086830f4a09047114fb1935e2292735cabf06ea29f272cc28b100a1d043808e6b16262c743d292e71f620fc41c29507114a3964652945ca5cf39ac402828b0e821c040238fb107e24c44a8788a51cb243849738ab09cb31d9472c4fb1900a39ac7d89404aa1738cc558540596322c4c9838a049cb32c4c3418e589f6323843284e6b851620143a087011f620fc4a86950b2a0e22947818385280a1d9498287011cd5542e98283f1070a011ca8788a51e06542c870834106920c5c20983150ffe3afc692853309161e6c27882f129d6046c11382d108d5543e1c283f1176a07d417894eb06820c5411382d1059611b444a82aeaa1b3ec414588050e824dac3808f292622541c1c2858d2a1254343418afb1c5f38bc568550987e20d041a483152a1154361f89507114a542e3b28e6aaa130fc44528789135e1e2c78b80c9278a14643ff4f17828e3c5c8e15507870a0fc45da862b03ea5012988c38507e2011c98888a5135e032c0d8817d025a3d742f692d4a62319441f88bb5112a07d417894eb2622530c1134fb185161c047d8936b286909266e580631ef60fe41a08347049203240b58d0f0c321a943a881d2a79f4f3c452550586260f9c64993cfa5ca032c4d74fb1a6d61c047d89352a3b70ff48c54fb1900a2384328828b0e821c041c580470bda4f3c8ed84971f614f3e328858d1e02227445086571e060f9c81e81b517a64f1409651db8bda011c1c5858d0c522ed481e81f5068220f418b8315279e2db425c894b8aee13c2328d1db22c9060e47d88e9129623cc32880450305540e4e48256aa030a040e954ff9e7e4f3aa7ec8dd114e11d40d88c7ca90f2b646988ae8a62707fc0e381c3262520169b58805290e2c8292fc31924bd53ee18c83c4a0b3067c82c54f99b7a2b9aa7bc2cd0781374630a8dd10c3153d613883bea9e715ec54554f18f2a0fcc45350e3802a438aa77d241083a11c2a76c017019953ae1c281f504ad53a67068ef2a9cf2ed4301860507d209e4a0f883d078942fe85f8a6e900b1cf440254e584f236e4a618990a9b3))))) (q (q (q (ReplayFast.packedGroup 6 0x98c033817f02b223ec48e8254921b03841aa425582760e8a0dec28b04aa1854288861716f6372c0118741045a3c040de8fe7135e225c0a28991121a05ac18a81eb068d24361168765158a2ac454d83ff061a4d8c56b8b13161628ac4f5870115062cec7638ae716520f2c18693830d06243470392ca921b4e0c6c980bb12193f9e98794611f5d3b1e3d694b0837b08b45628ab10516008c54d8511025e372c56b8b010e862c4c5858b1d145627ac4d387010d4a1d3446593c3132222947bd8faf012e05141e4951707f62a0c59d82b115ce2ca41469383037a24343138c72921b4e0c76341bd87fe0c349c186830ee20aec31388fb121a381c35b81bd0745381e2ce832685774e0c7034255976a1e2c831861f045a2b141458ad727062c2c5588023145627ac15d9535208e5494a2685191f5e26443368097153609545738b2915060f2c703cd930182381c4d68e3e9c0f4e0c69842bb976a1e2c831861f045a2b141458ad727062c045898b0b00462ac451589eb0e021a8c465899107fa025c12a8a83210a293415d8ae71652381c763cd93018231ca12ac28b0e823f9c12a4e0795360ff43519063158a2b5c5808ab115060f2c8428a4d05762b9c5948e3f0d5e34c25bfc423084a3eba271d32b29f108b601184e316fe5094116883b1d8e54bc682922d176a51e470381f3287a1f82916c79903e21b5a763c22d0b1a20fc41d828b0046138c5bf93dd284a230c465947919a63b1ca998c350d961e5c44b922d068e18646bc80cb1d7e156c92455338b2620ec36b81f327864d7c2154ec79076230c66988cb107e4f740fc8e230dae1e5c44b922d1af1334e5da889503f61b5a116c02309c62dfc3808ec72a5e553c66986170c2a157ca3c9533165208b2a99c6151e52185aa3cc28b16fe553c9ee87470e0251e2669c0232a9e0a2c2718b7f284a3b1ca978701176a18a431587992a662ca466981fb07ee1b5c41e8699068e506499a861caa6754bc6d854198abe1472763c28b09c62dfca9994192a9e3b1caa5522d914a30d4365954c9d8f185c596870111964714116d335245a08b476388a50d96535c4375551a9222c42916c70110821b04916886eaa972cb4aa5554f8e6e2dfaaa6c16b068d50661458b7f27ba50945da87990e6e55341fb81fb0dae20f434c869b2a52232c1a3839f2832031c03b554d89c62dfca9987371652552e3808cd2aa77006c34c8eb0aa670a2c9ee8f350cda54cc30b86151c463ca2a99c28b0cda3cd49ee86290c56388c7624b7f8e0254ec5bf549983d654ca682c5950b264ddca4c4b7f8046138c682952f0e022dfc30b86150abe3ca45949383265d36c68f88ec496ff3414271828b0e024e0ca93862b0c521d1c38091f116fe36c2794d4b11f9e02a403191fb09721472682d3830046138c3a3828b0e02417468291e11e5150d65608369152d4e46570879f15c9341668280230e822ed41fb81f50e8e0a2c38094351f6b2ed44618f350cda2254a0c4d0585161c046828f0111a23ed2932c01f156d3ed63a38fb4a3c3185ca58866d1f9e545c78188a49a0b1d1c14587011a0a22549324e2380fe4e42682c28b1c4623446824ec5a96236c42f68ec501e119b68f08f3482a301fc00c851302a21872271c0230cda1d043c18697284a1b5c9ec93e709c555263358617055254e60b6806689c7008c336874105164f7434b8783284a1b5c9ec84e28cdb1cdc9c1874705161c0433688d124c919b63a387012a7219b2aa3c5111ba1551638093928cdb19b43a387012a8a185428887491ef63ed2aa2c28b0cda1f5c3ea87470e022ed43c5802b1c463ea49a49434aa8750043a9952ca69352c49a480ef1911388e3a38e22a7172ca49c54b278e8e2c9a9a4d349007652c29c5c747271555065488a8b14da287451b466d851619b4a9fc8d101f519b6380953b0cd954f67bd85110eb554ee3a395398b1a50d28c8ca7b0d0629f2434c83b176a181c4f8466d85161d1c3808b2710d22ca47f38b3484ab19441458bb50c52225444c81f50056418ca9c807f0aee46445d48077062e0d1c1a080c704aa19b2a9cc1f511965066a0c842a9fcf194498d934929623cd47d48fe700760c5c0548f2f0c2e18743a68bb5113207d4a0c553793fe26b2a9acf01176a18ac80d829f23f9381e2ca883f0abe4ddc30c81f31c0d54ce703943d0c32157c3f055318ac6157c24a807aaa5f01fc03e87e0aa5b18749f1944aa3e3158c8f8552b81523b1430e85310c2d49262f99248aa5320f43608340a11b1a5c8465461a862518403c55278e8e3ca2a92c51713e15486a9088c6a4cb49945935523895e2f0aa90c2d50b1a4784a588b5923e23222a8fc191033604aaa8ec38503d60d229e9c38527a536c6a5893191f9e12e46d8551b85e211aaa88c0630a7e3742011c72f0045525658993632929543e298861ca9c32a84a0d8c5b15155376528820f14f95176568941b1abd45b634b9345211b1d7411586d680470a2c0118867919e48cc3fecbb50f2a45b2011cbb910ce0a2c3fe8023131a368a3fec8670516233c8468ae715ae15ec995938315622c4c585868315360c343fe8da311824fd47278b18a7eb0b3490f860319051ff614588cf15360ff484687010ffa187c5da8cb515062cec75ccb2916261a0c5738ad70af62ac41868a2b13d6269c9fa8bfd1d71) (ReplayFast.packedGroup 6 0x65c7268f8b919a2e2c44e87490c3139360de810d119a21fc1ad94b11d0221e45c59521118e0b54215817f1c463ed41fe879d0e0218a431592e30aee406c2658d15079213c4020907325d2553c6e293311c9a37c44b989f714c2294c52d890d21aa3d1c6968f8aaa5b54b441d87609c9b2af45448a57041e3932aa7d551155d553655e954ba1a2295a7f3cfe71501550e56f8a7514b64344571553594f61d9c53f55339c52543299fca7b14a23c3453848799d0204340de88cd118e2e2c9e68d1920ea03ec2128e630abe156499f8bb511360a9ca8b8879072a01242788d150b260542a8bc87f08ea17c40d9550d80321654a0c861ca96306f408688cd263619449878fb4a67f2334463889d1e064cfaa4cc629176a40f4155889e821b06f4399810ca5bf40a45bd903c821b06f439f810ca417482c994422388ea4d340c8805e821b06f49ad810d0e72379c9ca82231202295454394791c924b7aa3fca8514d60cb4527546d94fa2bec5238abf28da4212a3cc9011555514e24e88ff11ea51f29a4ca6b21a22c6a74ad27515c9379e5548a7b161a379c0eb422390962124539410d837a1cfc9a4935b037a4c6c1118aab162a2c1454a8a6311161044a29810d161e4c3c3b38e95157d514e9848b14a69306f498d93491621512e4458c86a6931cfc111533fa6723742111c1bd26361c0499f8223261e4d242c694b10bd608b42e5848b0ab63f3e28e80630c523f3c30b530fa79a236c1c4907507e2322c5da910f240b0aac902930f06812fce5518ab3154e2fcc55653eb8ece3a5299fc1bd263604348eb933f26934d245598aa914aa39245435349a6924e0657c8b0314be392454853499e0a34249c09349184a1e949f18b8115194f8e3d2863b1a514e06a3f8a6aa6932c3497a8a931f7b222c62c4d09958e2adc6018fbd0c76342299fcf05155e2c7c97c947aa637236465a8bb52499492e92588a0a61f02940664757a5d21d5a96fcb1f10ae47fa965c3fd1ac549266f58a58a3ff4cfc58f51ed897a12e428e822ca3c30b44113505d950a411e56c8ae91bc2293a7f3cae515aa378452546658d3619927dac8c71186388c731494b807e01ec4a54f29a8a62c32763cb470f3e2c6a762c0132701088e58b8b1f14ce32a454c410d8b1a06f42f585cb097212f4a7f94b126363ea4420822d2692088ca1487530eb2043421682d706020a8c15283469d7300449f54e818e7206f273cc88b1071381e6e288389b63070401e45878b0e2a8269fd2df1619341656987af15b1319e1868e8084c7230c13188c696f71e5ca864b63979a3eba1d1c74710710aee1af8a8284c747c4731422d8c2a47b430e41bd837a1cdc1168a69037a0a2c9ee8ac5292a2ac2124c307109a138a0dec22d1616098c58c8ab1111e09240de8b130d060a2c468952126c62a6c9c18ad71b7e2b9a131c2492a7e0a2a124c1bd00461d041168b0b15622c4c145870104922c64a978263107615e441f858d0b2a34149c1932b16520aec1d1949915050e8e3418d3e857716542c6883f0af220ec5da8e0703d2231ca1e842a84c708b4011824915622c2c58c888f037a54bc589868304c6185c30a855f27062b5c54d8f2916f5098e1458023049208b45588b0b1632223c0de952f16261a0c314862b27062b5c54d8db116f509261168ac5037a2c2c011874115622c74589828b057620ec41f85930b1a165499589910c0e2d8c0f58249135e4bcc54d8f7b07920c341ff85110ec21864131812f07452d8e4c881bb15ce1f5c3ea8faf02fe2b143ce8683156228ac4d3870115060c1c1e58c668c0f2ed4303878b27c50aee11681bd05161f5c3ea8faf16262c2c34182bb0ca23ea45d4889516c52ea66e5944b0c2d2d8e145802b0faa1f5c7d4934926563ebc3ce8b130e022ed45d49542857708b456281bd05161f5c3ea8faf15062d8c5898023163a0aec55883071616212c34184e315ad0aee5738ab1158a2a0c1e5830716161f5c3ea8faf02fe1e743418a2b134e1c0441282bb1b96185c0a589910376319e54d8b3b07fe243486a94e2857720945738ab1158a2a0c1e58307161628ac4f5861f15ae2ca454d8b3b07fe243415d4ba998ce2ea25b1c22d156252c40768a4d16022a6c21fc3ff210906f6145905d045a2c2c0de8b1916262ac44478683087e15e42c6938326562d8a703cad727062c2c58e8b190ece28ac4f5861f176a18ac44c8baf03d24bcc5418be30b4619b60608240887f0a2c011822d15621c0458e81bd158a47fc5808b0b16321d9c589879f111e28ac4f589a70cda185c09787f10fe615ac8f0932b15ce2a6c722830d095e0e9c21f8e788cdb0a2c116802315621d040de8b0b16322c4c4478683176a19b49c18ad707ee07d454d8fb516f70c34271466d845a2c2c541884b05161c0455881bd158a187c314862b16f62a6c59d83ff1d7219b47624b7b845a2ac40de8ad7060e2c2c4258b191626223c341828b09c609567118f34837b008c3a0822d16260a2c380953f037a20ec41f85930b1a1654434932b13220954a9e81eb049226ba12ac8cb07fa164c2ca89910b1a2b9c434883b2a7e2b1456b938316162ac458e8a2b13d6269c54183070796388c54d8b3b121a09547038b7b135d381e9c1890d114a418c77b806716f7056463942558bea1d943b98771114a1d7483194311dee)) (q (ReplayFast.packedGroup 6 0x236c276950d168e2dcc5538aa3155e39945565511aa222bfaa86cae9293f2acc5278ac728f3445c54e53658bd617328f6caab154e55c45514b818a661e6a43cc10d10f2331c5c04e1d9092364a5c0c8790446225444c8bb509da04345c081fb0da61b6441d883d26160d041a3804910ee538c30e8ebf1776156c27b4b8190f2088c46d84ed08a6043470e9365168e51e45558aa9150e2e048f68a54a8f356049b2cb15163e4d948f6c5eb1819387646d91ed1c3a2d1c980cf0516e547fe5238a37148a1c0ca919194a3db3c149b88b0d15d22b6458a8ab3153a212463351b98b3e15ec55b509195b22acc542884d1145278656184052651228e5278a852aae2b1a43cc22311b613b4229810d26b621e4451953b272a47fc5a389e128e22404a3c8a8714aa1c2c65449e1aafe2a844268a6e91474d6ca2f8397198a4dc4451958115562a845548aa314de3ab454348a3a7b64c146e2935b26e22ba46de8ad890f3114c1118895176a187c46d937109da04344f08879114607dc5f9c3991ebd228e2c686d30d3217ac2e685cb097a55ea43cd2eb1c3a50348488e4d0af621e44268a79146a29b44518a8493c318a430f822311b6114c9b884ed27b621e42c689e10b9a47b42e549e188a613b49b8822311b64f6c2f588788447114c276810d0446227478088a11076163443e8bf327fe2dec96f8c3502da35e49bb908326b60e6470e81ed281a424436a849713c2527c843ca4f210e2a125f9c10d1e0221f444e88a1055a164c2c684ed1e061e6c5e9853d0a72374403f84cb17e63bdc1c7838d22ed2fce1ca839322ed088e229937109da043430f822327fe4b7c43d85eb0be221e470e940d2122213453e91b91509088e2768453021a088c65d935b2ace517a111c4ed08a604341118dbb261e30ac9ad93012a1a2fcc557550da6b652447638b7326cb2c34381933c8447187c229810d2a1a088c6159364a8ff2c245408a4b065a299a9d3d47f16194d969ed935b26e24d949d34223976a4f3415382ab0c522f741c9951304460962a88cad515ca292c54c92f9221954369ed845326e213b40868c2b10f34d6c9758e1d21225034726857b2612168c52780bf150913b60868879015b236487588d919061df444f8bb526360a9440887c310320aa45dc887d10f60e64276825b044e181c35280ac90f32364086887921d717c443d4fb5a1d62bea43cc8d91c324c6c6e28453177223640868e1d281a21e467fd0290f1a22745da887b054a0aa440c84e11c1121e65dc931b11b233fc3158bb518fa227c15282a910f220445d287e705a609641ad957299ff236444e8f01114231f43c9859302da21f425486191af233fc2ad855304a613ca7c5ca6d227e2a1270ecaa1154e2a8c9908ab314722a1c31d8df290f34f6c9ad890088a70434466887d2a1a114c32883891f69114e08688cd10f654342f5887d06b62e2c46382d507fa1e7422991d7085605fc0cb8f8b0c5218ac5da92e3203626bc1e4829f2a5a1d4c62285f127b6371497493291c3a39345378879150d38769ed8dc525d24ca47268e1d23462a2270ec879146a445c5384879981e38744868a47147627cc52286830e0621e2726ce4d14e930565668ab514e6421451e4453821a2334a86887d118e2e2c7da8e632a5e30549e68393072a346422685590abe544402488a109e654cc2298d150b261872a86cbb9263638bc76a810d119a21ec43e835b1716231c16a83fd1b8a10ac0cb950d107656142f895832ae74f6c974957315162a245368a370796434aab9d3db2ae65624ac38ab71ac628eaac4ca75222a28d2ac3d3052b0e0f2c8698a3eab0f3874524888f1b7955ce564957314e556165bd878d1889560e5518a9f14de28e45188a869c9f393c55b8a3b14e2358c5444e4fa346393c1aa51a394da2a448428a369c9f468cac18e4f1491560e8428e1d15b93d3e7a78ac8aa1b4d5c7178f010c3a5434314862b2a66147463e801b09264f246cc5581968e55fe9ad8b72aafb1c2c372557b845a54ac5dd851d05fe55d2abcd18303f2098412e82eb044d55de2058a04aaeb14cc3684b79a5d62de28c1c1f3230549de0fc920d0daa128c93b55739ac628f28d3c5f1234d55c6ab58aac8eaf2b845728a5b0e161d5aab7ca491de2291aab6c4e1103155ae31d8d7ca25f0d848975569aaa60d9c51a55578796555aa2bd45704561d82ab3c39710f9331e2f88cc69b532a845668ac9156a36a456c55658be21af2848cacd156a2b6453990911479558e1c790aeaac3388c465555f8d321b42aaeca3b07fe28daaadc1c50da5556688b8a42aa770e5c857550d8c2e1874298851d2a1a54eaaabc30721a528665228a1914c1445e1ff9116aaa70d741b08a3aaaa32ad451e936f15162b2488bc30d222d548630b85eb012a17325e5c30d1795538e051816b019952c669685b2a1d72be45818a5f15fa43ac548540b8a7e14dc40c5073959a3a06aaa8a78837b3ce4091410d837a1ccc0864e4d95462b7455b9085147d04360de873f021921e686a8f4729c50436a5881bd021a2e2c46688c705aa0ff4740952110f237149748fb50856065caa78f8b0c3e18ac80d83c91c9a41cc2f8940b2aa65542aaacadd1bc2290aaa9cf991be2297c8428a32aaa32adc55a8abb1bea28ea726c1bd021a3a0443c88cd1f6a231c5c582d50856) (ReplayFast.packedGroup 6 0x393e1e590d29433088cac3884d0c5e0c7c50c89012ace213418f89010e7602b49b88fbf2a19286667f82232b0e5624469865b0cb2213450c8ab7011e15ec3e6898d27ea2a246a88ac094330f2c50c8add251628fc4c683fd19f128661838739079615ec7278a1907960c1c869897d1465393e469887d06b6393c641877d0f7e2ed417988109c9f0f2c4268307063e434caae8e4eab0f2ad467f8acf2b0e554267fc8d90e5a33faac3d5872acf236439d9566ab131ce42f88e5cab0f25f452c5585a6de3052ac0c5390aed55fe8418aa8aaf7418456c557385e207dc65b4d37a6e220e25d4cdcb132216545d4422381562b5c4268ab116264cac086831f1a6e1a04341868b16162c6411193dd0f0613b448086d1094e07dc5da93229a6f02ac5948ad7156234dc1114c7f8aea31faa89c84d0182189c2d14d3796022b9c2bd8b13265628ac4d395130fd255cc9ee8b331616555c69b5573964251aca255557909a4044ab488e9209e03042d14d378af627ac5158d3717fa555c5b355698ee607945f155578f521b8410a8a9aaa272ee458e422381562ac418f8222930b21344c24c679092319a0b3c84d02cd26e642e89b8a7332134aab49a18e0e2682901c8a9273135ce18d8d729137226c7a551d58e5e47528fac72f23e90fbe1f79202a7671c2c9d954ff8e8e3a824a7c30b129d3b1e3f48ec69a2f1f3c68b869d132a31c4461865f00e20b343b193450a66017c8e886fea5af21741aa80e301c24b5a4c2c3731309319e4308c6682cf30f40b354f990c236f24dcc0891371268635a89a098e7212c63953c9a4764f22860c38921811ab63a386ac921b21844864f179e2e019a9c2c8a92709472e42491caa9e3216464354eb909a364a4a5c0391295522e3a3948aa9af0ddc6f149278bae249aa62cdcf2a2535ce41e8d72a9631074a6246bf86261afa9b0c19526c14d4e3a39352a0731d1c81c53378e8e4cda98ac6a1262949a63a381d69e570c4c934489b91363caa90ac0652429480e0309202a213175c884517f908645fa2a8c8610aa143c618990f09a730c7c69c4b558e8e2d52206c8570819434e42690d299a7334c96f47b790b21eda5b6d37716d940464249010a87b535c7fc53af80ca4eba9e1c19f278525c62f28970a3bb006c8ee51ef8caa47ba677c72319dd467642d919c9983177c6604b2390b22c8a4a7c581129d302e3a38c0a9a170e846854d358e8e34d2195c84d0655503641f94fe9cb31f5c72c530985e253aa763c6db1d8d4b8e9718dcaa49f0c549274e9b8e8e3a6a932c8451cc1471e34a91c69a9f1c146a744438e8e110a610c747184124b63a3892c8eff1a943bf43358e8e0cd25f4c74717d148b63a3886c90d71d1c4354bd78e8e2f5a5abc74716ad45c61d0940ca2df10dcab4507d91ba53c27a8c69b24592cee18f8b3a9df320eca1e4169831a05a2775c18d22dd360e2428d829b9f0ab48b84d378c7a417c0718a9a996f0e446e74b359dfa127a3d8c67108911416044808b089513b63c1907c8447088c0558b29021a2c4c56b8b0115ce2a0c562884d060e0f2c2768b35124e1ec434086830a0a2c2a493c84d124d2cd659d8a829373069433894b0928718f43dcc1a50cf11ec63a183cb060e2b5c42685f504821a5c282c7831ea1090658e83cb060e2b5c4268ae7162628ac4f589a716662c2c12080bb064d09061e58307109a15ec193833103ca077412084810ee231ca240c8fb12862394257848117fa1412276c0ab1df22b5a111c0ab04461ec2206c40d0f7222da111c0ab044638bc3be8b292656043443c93e7120213b44dc8b351a6e29e24dccabf1372364455e49b98d2e41f436881ed03ee128c2538bb51dd626e259ad3e7166a29d465b8a849dd71654aa44b3586ea398243cd32b158a2c84a359060844702ac11187b195622a9c5518a9f17b629ba129c7b1042a3baa111c8790156088c5628b3504a5088e055822324ca21140558b29265634da932c0ab1df32a0c4268b1316321a2c447932b060e53e243cc0ab15ae13b65668ac908a72ad45ed8a7284a749945624223950629d459a801e81570434276822308a602acab8858d0bd61734440822d22f63afc69284f881570434276822308a616348eb85eb0b9a172c440887b045a12e475f88791a4a419c0898399012a094c77c8617176a226444a94c3055e4b443ac80ab1e5d21e634b8783215a3cbc05581c50639114e111887908a63c148eb84ed2ae64c245558aa715462a7c54387a51aa94c267829308a6031e9498055739e0a2abc56192b1a5f241826aac63b2339331e34b87830da2125c8eb8cc71aaa55cc60190a30f4a10149584d55a5d62a845518a3914de21346aa55739e0a475c5b95479879638fa988c7a51c662aec9888ab6a613222ca069308998f27845574879821a21e46639478aae31a5c3c193d90da551e62298a4f04462ba48eb8ac728f22aca43cc4530446475c782810d272a5594848422389da114c0868879044616342f78cc50b9a172c9ad8397071e12e425e957b28bd088e0868879198e088a99ecb15267a1c2c535422388a655c48f684ed08a6088c46d95812ae33714782937115d22b6458a8b1b150a1a2ca99c84d1b7954b62028e4ca62318ec9885523912e3e1481e552194f228d489f8a6c90f321e4a91858d2a41548e11184531e0a))) (q (q (ReplayFast.packedGroup 6 0x88c78280ab0c5e21e41208ae890f300b40568223015618bc43c8b0315763ef45484d0994ae4ecc54448799bce00b405580ad03ce088c31788791a124f8c6124de7805a02ac05681e7044618bc43c81932602527a43ccf05163e090644593d48447079c055862f119a088c53a8ab715ca194496f8ae315be1e7c3b38f0d19da296a111c22314f22a4432892df061a2bf457c888f10924cea111c57b25d2088c32892df19da443c1208a8915822af4186888f22a50ba65228bc1152509062eb857b2922090454b8a9314a609263818767176109065e089ed1465088e2eb857b14e229b44f68a5117823d8451a41e7815618bc0f38f05263642fc54241e78156196432d88d3263633fc53a90a927b6224c3e693f51b8a29b4acb8a7e815b02ac317802d156a2b24539885d2af64c6c4668ad50ca24b7c5698acf0f3e1d9c55a80ad1e1a1cfc52c40ad99765542016c0ad1626088c12086810d061a2c5858b1903ce09247d68783177200b45a4940f27bd09269ee8b0a83cf02b458982410d162c643418b0b0d022ac41838ad7109a27ac1118ac510f20f2c32c865b1b461f5c3c19431289a4a444c8809715362cec1ff89ed052a079c71f4241815a2ac41838ad715ce213412082492b0e2c82124c30726562b9c4689533111e03ec58c4241815a2b5c4268ab104462b141e582410492223c58c86970f062a6c71f81d509da0ba436b4249815a092456b4241815a2b5c5808ae715622b1411185f510f2379c3179123165209244478b3b048109261248ab09bcf368c183884d0f9a233c54d94f9111e2c646d4d3f5131934de1c98f2097c32c343c18b1a943327d45464481958e434c5274217957a434c52240ad844618bc2408827015a2b845558a19157e085c495d0611629085e5558a19157e2b4432c865b119a34dc0498b112732291c10b9083160924363b287fa842f266c55f89df104e0ac441a831f0d1235d43eb88c5152a0ff41ae890d26622f84114892b042e444a056ca1901590cee6438ad4815b0cec3418827105a18bc0568ab3155233fc6438aae91471e0c276822b0eb902b619d831f103e209c0568901105a36a43178193063e51ec45140ad86761a0c413831f19fe4c146f3873b01590cee19d8a19a7fe475c982433b8cb6196434586830d0228644668e2915522ab4756833a9c5339e4466868b0d061a047149325210623343418a9313da3d845304e79919a1a2c34186811cf24924992cac11d5a2af2924c68b0d061a04ac78ead27322922756c7830fae4d144624e79811e4e644ae4e29802200540099083129934de469868119fe4c143df8c830efa501c4624a198cb619643418681264a2b3c4f087d7119a1e0c9244481844612045688ae1155621342bd830714322c547828e789433196432d80931a6e235421188c50fae2c3c50c8b1115a238a475693ff160934de555862f157e34dc8f6cb151e0a418269bcae10cb619640498aab157e0f2c1838ad11a6e47b45885249918a501c44e51ed95562afc9cc8a47119a0c7c54a83ff1ec24cc2756d0d11ec2298a69bcad111260ff454a8a3106ba291c67f9567160a37ec5314481844618bc2408bb91d5a3c1469b8aa315d2512c5724d379d5a34dc55991d723d934de924857b109a3ab4782830723ae34da924cead1e0a2ee43178aa115aa512c56c4ead8cb2196c92495851c5139b62118e6c9c53235432d86590c5e0c7c83a8fd908e63ab49454473a79a475c9ff88d508462314164847308e20e4c5ee83f31b9e08142998ef9171b186c7148b8c9d5b3ab44ae558d97822a42924c8d513c2108c46282c927fe4f3483a8acf0eca49240d99585872a55fe2f88edaa49311cc1c99248a2670e542f89132aabb293c988cbc115393ab689391449433108c44949e180220054ac64481890220ac782885d15462adc1e5959b156e564c564489391a65052240c2230c5e28642408aaf154e2a7c4f0889315662f563d2919d150d224e557862f0bea22a432c865b119a0cec1588a8715462a84abf85d71406270c7568f6114aa2f54614879f0f4e038c4498b6693c32a843178a391546449c543448184462864ac2884d063e120448089e1032717c4023873f1fd219a40ce81931ea52786426831f11464c444f0448184462864ac2862f0cb2196caae8481156e566e54688cd13da3d8452d448189022b0c04788cd210617c47b0887f1512295caa6835b041e2b043eb88c507fa316a240c5f509025666466908292e72a644f68a6689032334aca8f61203a25cc4f6848114bd25ce8a28a9314a63fdc6f583fd0ece23143eb949a8903448c2eb830707fe27b448689f712e626dc5308ead0e06223c2bd9011079621341838327064a19b40ee81e50901565e44794f8ab2b3d84aa7555d84462864ac2862f2ab9564e8698a3eaabb0c7caae8ab71c9a0ffc546555daaba564651d91271511563e9cc8a44aabb4bacaae835d06e628daaaec84d060e303c9cc857b13e6557451b85b1060e12c425792d6ab0b18bc56a95852b1751ec56c4f25872e3c92ac2d585119a562aac6c0131379562e55a8f6126de3fdc52c5585863e5612a86c79f15a528661118a1915462a7c46c958b2b1a543451c558d954e2a845518ab311b237d430f8c8323d9562e32c865b067626341fe8a871462562451c5587911649d2a86c73921d5) (ReplayFast.packedGroup 6 0x2702132cae515c22ba43d28703139e283c4c58f052ad2099452d837103c60b8c512868f213a08e424d832311d223ec47988e500860c2c6f1426584521cfcab28add139e283c4c58fec82cf39640078f0527b61edc1328afb180a298c58a863b2246175c50f89df13361c4417181e306e215ec5128167047216cc05d80bf008623c44799143242211e481a4c0595f62c54782873f045218ec2eb8a1f13be266c2bd8985010616cc52380d50956011c1cb85f11bde006499642659cb2003c78293db10c600b4132850b0d0615ec5fec839060a2a42132c7b71cb2003c9ed82651d861c0c6028bfd13ee0dc48664bfd8bae15ec31d85b1095e12c46e68bfd14a53b0e4d58a2f14d62ff61b882e303c615ec38185d71d8628940b39557047202fc8d742659cb21edc00782290af61c0c2eb8ec31e0a4f6c60286bd1cd218ec04187a50af6175c341870317fa08a476186df04ca175c4c291fe9cd328bc4c28a4e8f6f39640078e791cd2299c58f8b110e0e078c3418a27134640d43db849b2183373454c4e699cf2396457f82290bae289c4f389a3130a1cfcab28a4a9cb339e40078ac915a22b3456c8ad50f4a18ec0c18ab49b9b0c14205835d25ad060e8ce8a8a801f39e4431802d119a0bd43b292fd03062c1c5828acf15be2af453d8b090f3e37340078a609b9b23347b08a931f7a29120c1c863005a233417a92fd0eca39e49ed81831f5629d45398a7914e22a0499f8a7d1f562a04381897713f64c1439f8f6110fa29b451a835b035203742eb857b10ba1ac44cc8df31352465424d80b92809060e431802d119a0bd497e87651cf217d472c8183156e2b0c560954b157e2174466873f1ec221f45448a3b06b60c1406e91270c5e39a446341839cb24c1446688a927b6373457d8aff15fa060c8688a5e83072b74381885d142e264c114873f1ec221f45488a4325d60d6c18280dd0d62391424e84b12ad225ac0c1905e9b9b39644668dcd1316283c4e78ae515c6550c8688f611fdb28fc97589849b9b39649ed8dcc9f7b28c489383fd01f93c8616e87f29d8700dc01991069b9b175c98288cd187a3b0c6e689df143e2c3c8688a63130a3d845234dcd8bae15eca8988cd10ba37ac6e68703218e1acc790861f0b3a22841e48deb1f7a27dc639830b203a0c9a7dec73f10fa0d6c193830b060a54da790cde10c9626b44fb8f6113e53b0e2eb8c3d1622279c5138deb14ce26147b08a4a9cb323345688ad50e06396217ac2f511393966564885d156a2b34505898715a62dbc5cf8b91096212bc7b08a8b147a4bacaa98d53175606a405b89989bf3396418d814f1bf11af62f8873f0d793ab628c829a9cb31f5c13f8e590d4614643b143bb87761d7a510c427144139e6431802d0ffb23643fe916a9c530d746a9911306aa4db42d94c67916622bc1fe879d176503ee3518ec2815b0d945af402d815a00b45908ab128d650b2016c02d015a2b9c55893dd15362c4c5858ad711a203ec58c888f18cd00b60568ab1005a2b14590888b080a524a6f3c78d0da647d4a6d416983f2460c172402d815a00b45418b1302d21a04341868b16162c645d4c78327b255c4a1286d682d302b4562802d15062ea40b44dcb8aaa2102667cbb50c2d2ea65588b1315362ea44f6873714d12ea65588a9b15ce5254534887903f20e2c8c18b8f808e0b96130825d058a089a0b4c0ad005a2a0c558883315ce2ea44478b19005205a4317810d158a2ac4172892ba92a29a2172cac515622a6c172838b10f3445c52642e595362b145588879222e293406589af008e24ac5da889903ea0d04130825d062a0b941134169815a2b5c573802d15062ac459488331752223c58c802927062b142bd8a9b17822934a4a8a69171e196432d8da31176331c0b480c7019626bca18802f132105a6023838b02d24f3c1a283f9207a07ac888851126be3d7496a861a82d320fc18b83151f462644091851902d2186a663c603176a22547f64b8f95ae15ec5e08a4d071604342bd8bc1149a21e402380b5019626bc6c9861f1257229419f892b04c201f45c748798ca221e418b83151322372c5da8899257d21e63288343113221e25d4c0ad15ae2ac49c1932b15ce28666df8a9a92570fe4aa3903c90f30d141a181eb07f240f45d495469067233c65a8bb5249636b2111c697199d02b601680ad04464c3c53e4223a61e088a239ca1915d1088e055862f14de29d442e8bb91502088ca258a84844702ac53a8a730c5e196432d88d5215241d423981b3218255fa056c0ab0c5e00b4056882704462aac55f892b1c5229f2111c0ad106600b43418879154629bc55480ab0c5e088c5434879815a1a2c3418827105a02ac317802d10f2379c6638e790e6655c4a118b1a9cf318bc9be4cc7904e207c0558a851202464453f87330326331a6f3c0ab0cb2196c6f38e29919a194496f93049bcf1a2c340919114fe42a44668eac90f34c6c67f91908493519c54b42418d06523a056c0ab0c5e00b40568aab157e47b45688afb015618bc570857b0bae29f454a8bc1148e079e466910e815b00b40568a6f1546217454f80ab0c5e2a1c98d8aaf03ce4f9455941e7a6362abc5438a9f26422a8c055862f03ce29541208aa904472a9c55085d704450906466865104922ab2111cbc12ac628e20f3c8cd19d902b601680ad03ce)) (q (ReplayFast.packedGroup 6 0x34bc0ff918b00ca0aac649889f0c3e412c81384331e2e02044248577213a3172860c63b1df942768bd887710ea13da825cab5159e2b5456c8ad327d62962813c5d726062aec7f6caf915fe2bf49f58a5e8327264c4c18dcd0d4e218c016800f07ce0c4c1c6930b068607d45da86bf268e064ca714dcd90c600b4007831328ea218c016800f07ce264c4c183131b9a3b0c0a38ca703fe0aac64986091d2d3d4657d938115fd3c5e9a58b0c9dfb2d1c45b4ec386261afc1e2806500c234bc98e4dcd90c600b41f38313071a4c2c1a181f50d7e1af4a714993801e4c6c4c94c5d9bca3d6a4c9c00f13262ff646686509327218c016800f132620ec35186a5143d2e6669781ff055236e250fc31307ce2e6488c8f7900f2287a5cccbb519261e2478b49939306218c016800f13262cd6140801706260f9c8c5924f078a051c4d78ca727824c4a4c9c863005a003c07dc31307ce264c6d38341071e538c42080fb188e16549af8a1f80ee10ca4c9c313132607fc15593c11ef1264e1f38313071a07d41a18bb52a0a324ca7187891e2e311c2c9935f278610ca4c1c863005a11ec0074939a766296249ac06103f62df248ec3e500ce051c35f48f9963e2c6c54e93b314d5220e1c68d2a8dbb1cd41c6920c8d1b0c4c1f29185068607ec06580668b3b1ccc441447b86264b7c1f38a1f064611ec44a86290c562ed48d08ca7230a16540a78db910ea311c13894170db111ee1f38c93186a1e5c3cc81472386311c878827b0866067c03f8d7886471a5c3c191a1013f1b5c01586d2801f218c016800f143e027c574800f156e2b84431802d19fe11ec2058323140a2b8a191c6970f060c8c8138899176a09e4a0f93c10b33182c1e143238f0619ac0178323247511ee546809f801e218c016809f143e2afc431802d1e0a2c542cc879d19fe2d1c34b87830eb61d74288827908f5166657d8b151aaa2a5204fc00f10c600b404f8cff143e167458f8599168d167650f8cff0b323b1a275c76326ee13aa2ccc7830d2e287c39984ed0da2128c253919b08f748eca314417a1e60a120b3d1d30da21b6427c82a9053a3d4434c8db90071041e20382dd089103660d48373017e175c4cc409f82ce003c431802d013e03640838a570e1633fc5614107aa762aec2bd8a3b143e2b1c31d8df31511036655d85d7140e260c538885d0af6287c563863b010616cc25580d914ae1a3c544830506be038c10780e106a6105c69640d98e66035406c8a3b19fe11ea06cc0dd1511027e42e81670af6003c76187e92222027c53c8a850bae18ec04185b301aa12ac39981070e16036452841078fd221740838a5114da52741b2820f106a2d7a083c57b14f218ec39985d710ba16cc255808301aa036623d9520813f444442e81670af6218c016884d013e142c06c868d17f9027e761809f0e16059c426911110ba15ec2eb8c3d020e29ac4fb863b0b6612c42578dcd14a5041e007953b020d11ee1cb80470be23d4c82584f71d6e129c03f8576827b34842bb410782ce175c761809f0e16444442e800f0d5204f451b80bf06e606a46f08c5d020e189447c85850c762a7209ec57b10ba175c863830506ba04f4517909d149d04f642e863b16be1b742d9409fa222027c36f80d99606285c4c98863005a142c54885991b99027e0b38ec32222003c431802d074217d42ce86a901b215ec42e85d7218e213461e95130dbe027c529813d13fe0dc4171868f0c4a11ec0ef8b990b491b7e42e84af2991077e47888fb0086077c11c447b90ba1aa423d849f1fda24e41858a2900a504f642e8a530d1e15ec59a409f8af621742eb90c7109a30f4a8986a9060a0d746a98f470dbe189404f85a5017604f4860820f16be28ba09ec30510ba29ac4fb813c8dbf15ec42e85d7218e213461e859f0c9611ec77e8fec81b315ec42e85d7218e213461e80bf06e606a46f0897118ba041c31280d908f61b7c47c459d801e059c88886bd228504f631d840b1c51027e7a3857b08f6167424f8009126a038404f891d02792cd62eb90c7109a30f4354859f0c9611ec59a51438452175c3549143017e0dcc0d48de118ba041c312847b11f3011447c849ea28721342eb8c3d10ba15ec52789f30c7616cc25884af1b9a28da84ec1a90bae21742bd916f01ba37cc2db89a9020a18f436e804506b223c42038906966b239449a8b349fdb1aa4004868f1e8e294a36fc68f001111ee42e84af08f61b7a761c00f213a003c7f68167109a444442e857b001e175c61e8ec2a223218c0168a1f001d430642e868f041e354c3729113080e34b284eccff15013fb667f8afe9d8733fc5138b1f25f216cc25884af218115465218551152139e632d81838852231a0b3c00f02ce060c431802d15a21e9450f8ad88307218c016800f156a2b3450f8ad90c76060a72cc30516bd30165e08a8a943f23343dbd02916f648ea132c397197d059e67f8ad4801f39e4007816714fa29d45398a7914f62a04542857b0bae18ec2d884af096225dc4fd80831e1e2f0c5364167801e3c1472c8167161a2af457c92f515be175c2bd8a1b132e2c142d984b1095e3734549416782ce2adc55f8e791586396455d85d7001e2b1c31d857b0b6212bc258826488f31c0cab44265940e260c0418f0f17862a220b3ce7902ce003c72c93db04c90c8e28893e91ba6) (q (ReplayFast.packedGroup 6 0x37b658d9231150934de182912e9a0b1b5415586d0971b01f403f8eac801f003c2c680ab0caa17ac98c85cd119a37b2055d1af005e003c92e85eb1c1a34149b880ab0cae18bc2c688db279a4c3c83a90211a6e21ec3b28b8d1fb24d6c5da8dcf054e4bbc1fe91c3162a29ac87b8a84a3872d1c45c51afa7fe00ba5c6c8a107e62e045c64d05a3ae00ba511c4612231267e6828ad091fb267c4f18a2311f946b64cb89db143623f28d0c03f0076174a706d1a1005e003c2c688db23ae4ffc44d902129d2107c20e85eb16d64fdc70651a1801e00bc8cdc3931e4545e61b08de2a2a7089c12f489b91b6226c6a251438d3646b288cd4f707890bfe2e685cb01d612e417f91ad1efd44461078b5ea1f7206440782c905f13d4655f8f511511431e34c869b13790cb6182832ca1832aec62c8a90805f003c01790ab91b238625b5cf7f01e22daa848c4f709ea14d42bb402fa12200bc8558c24998b0e3c66250aba6b600bc055862f17a942469ad802f015618bc00785eb18aa06cc5ea9090a13b2a9c5668abb1486393c53c5027872e33127dccab5147a0d9c5454bd597aa3c2c54f4bd5a8a23ee47858bd49f733c2c5574f6d90ae51027b4cca915153c7630e90ab0c2d32fe78e8b0c819f4344542402f805e003c2c680cf29d217ac01780cf001e163465f8e0d0c5e195c07885cf09564d6c98283ab162a2c3458f8ec71ed938362c685cd1c1a0254078861d0c2e01fc8554f3d97222b52244c4f5091237ba78bd0d114c535766ea8b06997f00bc067800f0b1a32fc78b8d5d1e7a2c545638b1f14d62c6c76392a09e7b18bc9ad83aa9abb4d6c2e584b91efe3cf466287011ed2357478e4f6987ce3e726aecd5d1dfa3da47dac35d06ca294279ed35b06b60e3c6ae8f1d950a4d2458f4d5d9dfa357455f8a5715823f946544efd94da52d454b4d5d8816173406a83b329ba0d6265fc1b3001d11eea9a8a8087670d746ae416795262a5c3b38a98819f00bc007858d019e1a6434d847b1efe0ecc0a78ad115b22b4c682816710ae221c6314be18f2e229223dc5eb001d0ece067847b005e003c1d98be1073232fa5f0c6990b1a1a6c7bf814f02ce194c32b8011107a03ac0598f5f0e66420c08e8be11ba62eec75f90668767003c01780cf0d32163434d8f7f029e059c3298657002218bc23d873510f62f846e98f1d07652f865da889904e236e21d9d35b1ba622945dd83c90db207541d58a85158e2a744268e3e87573bf4a5c8efd1afa52da0b3c58d0b961734a95855b0c39033e017935b019e2b4455a8ad915a63414545840b1da1033e00785eb019e003c2c6935b10820c6c18c830308f600bc7bf8f3d0c5e194ca6683b30c562ed43028c35174e059c1fe82c70756075477e8a8514d6535c5274167801e00bc067847b0b1a210418c831b1e7a18bc32983b30c5630d431485771efe1ccc251816687671634420831b06323dfc9ad847b0d520ecc61a81470c362eec80b87011f6a2c5458f8a9d14d64ecc5f04fb5968e3ee48ce8f69957e3d4652b8ca915810ece1d988a50a1a48ea79ec58d1efe172c70684830916405c30a8629279240a443a90ae819f003c23d85eb019d3b0e36888a5094a48ea0dbc62b176a30d47c940cf8e6a1634420831b06323da443d8f7f072e033c7068657036e03c42e784830da230d444b889522f138362c685cb0b9a122c04a861c9b9b0aa41024d118bd61cfc43d4c5d8bca2612017c02f05eb4bf417a402f801e1634017883d0d461a942f58f7f029e2cd46dc8e27078209fc32b8432966b226491d85111ba500be2c688410bd600ba0d9c3970bde3cf2017c58d06320c6c7bf8519005e26bc44a90fa805f00bca7383bc83271664a0f400f90c600b40078b35001e2ee40d9819315d22b840078863005a2b9468888db23ae4f341f08d4515c618a45da82a7151a32a452d839324e23d8423a841f1ec530c64718d2e8367003c5dc81b297fb237c39d8c30836706cc987800e8367003c431802d03662cd621088d507c235143148a1fa4e2226a0d9ca1f0326003c431802d11b64f341f08d4520ea2ed41538b351f6a0e4ca628475083e3d840d94b35801e218c0168a1f03262cd45688243159e2b545698ad928361c0c6c24b35801e218c01688db1a8a4f345da82a70c3e287c2bd8b35150a2ff41ca93f897fb236c6a293cd176a0a9c1f0907508da107ca8b4b3591b635147828b350726317444d4b3591b60f847828c5d08d9287e8eb800e93072b4456a893915a5064e9ff800e81f70e54857400f90c600b4007819301f6287c4c18bfd1b99287e87488d326ae39e494549c183f24c2a07dc19315c203ec5718ae9156e55dc54640fb8326003c43180fb0059036e41c859f06220c3c06d40fba6360c8c50f80fb0d46270250fc32326361a9459a49c19382165450f4193801e4c6c0c949938c5e35f20c9c9831326218c016800f1b9a064a5d8c70b1761373618983e7119a227c4508f03176a52641508db9194d064e0c989831326218c016800f06260f9c9278f171c1a324c6e68765162a2b1c58f8a6b1d8e3c32706c0170c562ed40f78ca69b9b260c0c9800f10c600b41f3924f1ea2264c00b8f050626324c7818ca70386462c62ec3fd218123e647c8b148327264c4c18863005a003c18983e71b9a3834353848f03263b0c0a68147194e) (ReplayFast.packedGroup 6 0x16347d34c4b801e3bcc07a820526fa05340cf807718961c9c6b94c4b8326312a6b9c0f526fa003c7798d7300ed4e0657293270b654df600782051de62d7c99f5379802609ec1e3934b8e4e0ef299fc66925563d6220bc417078d4cc616482c50ded46be16582cf0ded3b269c291ae81eb081400780811ada15842b286f50e523b2407a88409d93020403f883f26ee183c7645093a1262b526afcd5f1591085e5679351042d3dde13c87810eb93bf68408b0c840b1ff41024e5b829e396c5c143b98de6204a102c3b91dfa20ec00786a10d3e01ec0a7861d170614c434e808100fe081491d8db91eee3d2c2195325aa862b92989c3951e653f9628b87d117b13bf677e831910824c4c40686091fc94c4e10283b9216b020403f84329fcb0c643148bb5247609d41e24efd840a0ee49bb8ef3108242d403d4e5baa1e396a5afc727001d181e2c98595232d0ef67ac805f16b21bda1dcc00f0e4e003c1dc86950d3a1a8434f931316bd0ee60078727040a003c1dc831917a20ef474a86f700be107c0a686069d2b0b543f14607801e08141dc83191e5e2f441de8f0907fa081c10d81c9078a0f9c91d86292602181c5638a8522262a72303d3db1e12412c9bc8607110e1a1477e8ed121421e841828e948c0f4df454b43bd863247dc3038281114a0f140a389ae87733bcc1dc859326be52ec03b91d708650ee67798fe510820ee430b861d0c560ef4a5d848b264a0b5416886fe877b0edc8eb83bd23fa01dc7a44ef38b2a3bca7f2d1970b2621047f283b90c5618741de848b053508163fe8204a49f03cc8dcc1b90341465e01e803f0df53f9630a8617029a3d64245803e840b003c5b082049b0f12fc9004d7389760a6a5b0ccd911352d7e007883b0d3e1a8434e934b0e5239a2406c8db1a89086600a801323410816007820516be163410c84c90bd6172a10cc6290b1a086434e8e5b101908665da86290b1a064c7978e5b063235cc10c92ab16c24cfc14d4b5f8b1a2e0c30b8219101b1a7c35091a08433210418c92ab274908160078205043220f434f86a100f6053c5c190f317690866406861f001e0814040807f0e4e01d43e8879d085e474c25f82190c562ed48cb81b5294e15bc420861d25aa0c6c1898f5316da4f6c9758497290e4bac9ed8f0916be221c6c38c1123722ad26c3ca9126622a625afcae3158252dc54b8a7f14622922406c205001e020403f872700ea15643e8879d085e081c25f82191706203403d856f2402125c254853d19263c249ed924f197e4de477e937d0d0a2d7c1828a811b0e29425afc6b11fca3ed45af537da6fa29fa9bcd3791525493e784847b249e11ec0b3937926fa1d9c5728aff1aaa2b0a9becac1296e444a9bccabd25ea2c1c9b6c88718b12036040807f0b26203430a535194f60c14549429b8df61bd416987e2840b0864007829b040a1a7c350869d269618a468a85771cb600fc900534b801e1a74350869f10762e0c30a93ad007e3afc90042058536003c1028bb50326529c4208d730e4e4d2625d91dca67f2ed4a538193092a182c5d393258fc6375a8f6caff14f24c9457e50938f422b4a77cd0931605081614d8219001e2e0c5d0872723da20fc2c994bb26761f8c8978ef9077e0fa48c58204a6771bdc10f81c926a24882992ca5f21a22be214dc219001e1ca414d883b0d3e1a8434e8e69262718a468a85771cb600fc01c84f29cd32e0c30a93ad007e00e42a8cebf09e50a6e00787290aa22ed4a538841032635cc25d93130df6087414d41938c5248ec5da862b135e09e40c94551801e1ca4114821917062e848f68579107e164ca5d821b0dee1e743f1807d225e0b249d883bf1b6a0f24a8892db0aa239a298eca7524eb287451f4e699e124c722a8d27525d615449929331060a39a453a5331951a2a747328a96a64b3c2456f8b0d1aaa2a4a96dcab5156e2aec5638a89227e28ea93ad2eb27b63c2496d9275263b2b245668ad91aaa2a2a93ad2eb24ea15465818add0aa229e293ad2751cd22ba453a8a3f081633e2734cf091aaa26ac4f78e69150949d65468a9d152e221c3429274a5b72b7c58692f505d147b642086150c2e47b46b94ba1974220fc96d87890a222294a238618974321049318ba10f162292989cbb50916182c37a8ba70fc548de5678adf161a4bd480343bd935e0ef28f6c48b029a3d6637d8d9d0de90866007871b0d2a086403f8081085e474c25f923f0ab248dc8cb92011706129c8f6923b1eb148de34a81b704364de28e9c55f0ab61bd28cbc6292476465a2ccd1d3246e1b4210cc00f0e361a5410c931306461662989c71b0d2a4c3c5da8d05294e128c6b98840a61f4c040a38c3527721b422ccc2f50f0613b4987889913ca16643b042198d2a06dc9879301029a051c9d08c3504321b448a193aca61f1e0c33593b70da14c0630c8d790a5e55d297ec61d029e0ee49088840a5df157c8a1861d029e4844a984db58e7e0e5c6da524f963e4d24586524ba6fe23e210cc07d01024d7c0f68218a4931a6434d8078a463564455b52118d321a6c03d51ff9dc647b65b684a300f5324618d8c90a3a71b5480b89e506320efa8e1c2ab040541d654e9075150946be56c8ae9153a449c527512f970609ec138934700f143de34b82790f0a1d8283acd63149d3ab668286d10a66019a706d4f31519))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x19645a58dd315ca1c3c2a88ade9ba7374c42287db0cb61964317857b1d8654d42a88b08aa6b1d1c3ed871314ce2e9c7e0c4ab200d3b0e38087470fb6196c32c87150e1e15443ed8b0714c22aa410e888f0dee1a0441c830d1525374e3ed865b0cb22b543878551159d2d2e06c865516524cbc4c2c7db0cb619649c185518d2a471c38e821f1eb24d7c25d884e88cb109c189860f188e053ca9a40d98caa2ca44c28b4b163256a45898b1d0e1629a459987010caa00b4213860f15ae2b145738a83160218142328047149a036454d44658caa00b48a1865908ca128c34c8ec32b0230d427981472aca186a232c655005a3f044c8814f1ba611942a855a9963a2c4c56b862f0caa2b9ca16d32b17b715ec2d884af096228ac4d3905f173e2f0c54d4b4b8caa2d2c57f8ae515862f6c540533b95c23b0456e4b4b8caa2614a168b430e122b8457d8bdb157d261632a87db130a2d2c58c8a8315622b1456b888f060e4cec58591c7040e4b8454d83ff22254cee573857b109a4b840ad4b4b8fb6195459493e71696471c10e8ffa96972d2caa7933b15fe2b945ed8ac2a6771c3cad48af896974f9ca9349858caa2ca499d8b4b16322c745808a83161643445858ad7158a2a0c51589eb134e109c3ed8a690e56556c6488967139256744c28a4ca6f30f2471f533b884e183c32d86590e3a4cec9bc831b2b092d2e3a384270fb61954594865b0cb218bca1687012a9e4cec9bc8c91235e0b2c37e84ab27021c3c5a595a995be2f6c55e542da7ce2eb632a9526974f1caca1649119142244444e4605976a18145d3460f907e183c5d6935eab4f4f9ca4855a596662c9aad1c07d0102214434e83bca77700649dd411988e2046423654b79ec611c29ddd4b7277556869df861cab3f10a4465559d843a566e023825a80471c8c0115597a4564e4a960c7c5258126664cc8a4ca19b27ec86689f6ab271c4c53352139b9e484aa2acb3b166e2a0a928c73724a146eea2a91bb1469564618b8342a9eb07dc12c4d058e3a1a5468253bf8ab6122c78e4b8787222e1a8bac1f322e944be21394f499d344bc67450f3885205348795039a77e40e2ac7d3b314d126660d48998ab0f438c2ee928aab0b1a54420557faafe2d0c42394aaaaff2cdc437499986ce2662abac4d304b555a67bd903d242555962458fc0aab71cac10e93790d421bdaaabc4bb0929553e540870f14f5552e77b88a4a2ef1d048bb55479086550e387932eaa6f2ccc9975535908254ce34f86a100f1548659b9392aa2f1cac12c550f86be2a6aa82c14b0c3953de34b8d04a9e70bcc0fa8260a9cf1a6c0f886d2a9bb30d403388a505521b4aa6bc4271195533618c801304f63abc1df54c987164832488cf03122153161568b80a96f052c78e54b5884a01c2a55c38110d53fee7fd886aa93f1a7c3508076a9331b2401554938a662292102c69f04093ad60d78eb4a9232cdc4355487843a4ae2a3ac3d511d9519e58e8b09150230e453354638d6640e40f18a82a8a300e401f9090a89712ec2774fcf9f9e08b2a23c0a5063950b610e86fca84b0c4c9d483e3053a0f12a11c48b1f41505e3ec9560a81f1a7c42054078d3e01eaa02c14d249d4fe61e58444a1f343e484853f786e228ca9fac6590cb600529f4c011002a00e29f2cb111532217caa753e38d2e05040a587852ab60c729efca912ab22a9a9e4c57709dd3ac688b8ae4892710ac46081970c3a3c7400c801b09263ac29e1c65918dd4f0658790d114f94ee646a865b22b1458e3e99162a76f474c2458f58a6af164c28c8fd4a6432a8c5509321150e37cc51c5231a4622ad2947c03f007a01e48cb86fd0d3a1f8a511c0f51446233473c4a2381ea003c511872111a643a49ab87c52441288e00787271445085e10b8a7a944703d45118659001e4cec9478011084e4ec64669244a6fb0e3c799533b8d420c640098eaf0fb64cea947c0f514461964007928f0d2a465c3038f591d2e00545db84830dee087480b528f81ea288c32c86550c5e003c94793798fb601e425d8fa0a51f4a2c00a914521c627842eb8ff1232e00fc01c895d0be21222511c0f5001e39a4947872714454a3e00780f51cd200443ec8b8a9cd3109c8e64a23801e288c35080f500261f6403a4a2381ea003c3fe883b0d3e1a7434a803f007201ec7348d1509e614dc2bb47fda32e08141de91cd002908163ec84c50de903d6007820501ea1a7c350869d0ffa05340cf92f08ffb1ff45114d738d2a20ec26085eb0912173c44081130091288e00787271ae6003c07a869d0d421a7c41e820526fa194c9bc803f0b824a3c0a7887b144622029becd73001e03d435082050cd23eb42b085650dfa08841c9818e9ae7003c393800f040a4df42b08d72a7431d9c6a5537d801e03d434e86a10d3e20f41029379010201ec0a78433082d4de69bc805f1d2a1bf29bcd37924421bf403c82cb19214de6a6582cf192201e207ac7fd01e94cfe8938a42a5e301f403b831b082d3e9e67280129ae7130433440f5840a35cc07a819f16c2003a779cd2f078935ce07a91d7001e1c9c102800f18964e841de91af1ae620fca554d73801e4bc4007820518960ef49d091af19224cfa07ac7fd01e9312e2b085650de903d6102800f01ea312c18c8bd10c1e4de403e819f22d21f8c393933a98973bcc1028c4b0b26) (ReplayFast.packedGroup 6 0x8c8e682d100fa39a45d691c7270628642bd82cd07fa230c8aa8eb316520ac4663888f0c7a18e46d189a713d628ac5588b1d15362c2c5b386710b2a31a4a958f1d266a05140da901102be445c1ad8365149a3d745344c698b2a31a2338c6390c7a0ac44f58a2b16ce02043ed82d1238e2c2c54d89a707fa01f4a9983bd0e02556c53482e306ca11240b08671217a36fa6d1c7db05a2471c6d1415f82be36fea3b8be511d20f342224da9879a23a25d6c0190d3e2eb437f488f998e28642d58023239a4b841688eb30fb639a459491c7270636a45588a9b1d8612ac6b38b1927a2223c6df4ec38b5615ec97085b29bef223c0ad4da98b562ca46d1cce51a272a645498cef8e1e2f5a672c36924c9331e50c85ab16522c048a88a9098d31a743ae8c15a3fa2254a134bad8b26122c7ea4a198b56008c8e682d122aa1f6c5948ad7156a2a2c1b491c70cb74e0c435465985c651f232ac71b0d2a3d62011ca19119a008c32d8659001e278432a928b21c6175c2bd862f228a2f04835895c9433008c50c4b4b86f2007a50cd3f50cb619646d189e10caa4a2c8a28681011e27261b4801e8d03004c00889e10ffe42a4117c363003d008e011822f001e1a044668994931b1a7439491628d03003c34e865b0cb24d2a229cb7515a908be011953f0046114c0118df90caa08bc0168b290d021a5cad24681804637e432a822f005a1a0442287d70cb619644c6870116661e0cab884ed286251345a181d526be2ed4420866b06060f2459b8324931b1a040118df90caa08bc016898596522f5a449c78320a613b2340c0231bf21954117802d1652183e59e931e845f008c229822e8c0b2d0443544538fae233c6d4422f80461a743eb822f163a114c3809163235e29a43ae87831f3d114e1178655163a008c5628b0116522b5c34e862f15364404229860514d1114e6fc8ab107fe1f5c1588ff708a62a0c66386508c0b1a74395916288a70ffc4f589a705c63fdc89883651aae2a0c1e6953d1fc637da117c0230d3a195459487d7045e2114435932f0e02458c8d786f71ff6257c3b1821f0a3245ca117cad5045e26149f3422f80462eb434e87010e2a458c52c4023804608bc00788d5229908be0118655045e1814229802c8c0b008c5dc80230caa2ca411793dd2b49114e468842307c218144504443967a4f74593422fa2aa008a06cc715265d008e06c87cd0046003c44988d30e420b441638c690dfa1354689402380461954117802d01b22ca441995a6845f08bc06c42ed966e007a124c453159908be21386052465008e06c865b0cb2008c38c8695077a2632011c0d91066036432d86550046110c176824927062ca46e2860f045e2b7c5838a930af6223c761898d0d0233ba117c22f158a4c3455b422f9432272458c8a7f045e29924e4c88f0d0a272250ccae714ea08bc52d49c98af63b0c7fd8a9a8c1f2ac45378aa918722952176cce505da0874307959d073a545a307c7cd1392080c16b82ab117e2042221c42713190a3e5e08a4c84932b5c55a8aa1159e29cc52c822f87960a3a06cc65501b2288c124902d0caa03640078249045e288c317844326fa4bac3078a1916962b7c3888a5a969715ec5a5871105d12d2e5198bc114a5286606c8a23049208bc32a800f08861c049d0460f8e022b3c38893a114b1110e2218b4b088628649ed8701111e30543ed860e94332aa450c871114a9110e5698443154108be06c824914461954117902d95aa4c9c5728b1716122abc42486851aa22a62232c86115310926007865b0cb21c6c34a83bd276108be11780d91446003c32a862f08ca2bf4571857b0bae2d2c9be824896972ab45608a7f169629949cc86bd14912d2e17183cb06e211141fe93b088cb08bc06c8a23001e19545a5846501b2003c32a8a23045e2d2c317937d2a6a4c848168add156e296c54691df147d40b62bd902d157a2a2442486851aa140b62bd82e91f321f6c8168a9114a628dc9d8954d87fa44a2816c849111e40b2a9ac0d9001e1c9c9d0c8cd1b7540b61ff830d0f5721842bd883906a6401c34087aa9f731a142bd8d50999b0c347614b4ba7b61f6c3938b4b111e3054307cdc50c1e3ee46668a7515be296c1e593a0999b0ffc447857b10c23b0c34086850dee333453d4fb9952629b44be8a52982b1f6c10e91cf0d02371460a8ab729f22a2260ac7db043a473c35e8dc50d0230541ff94f91c993b0e4308838982b2a4453688cd1ec2491451b83fd21092d2e5378aa90d0a1d9c50c902d0d652866551862f150e449c35e8a388c1f5534538422f81b2288c007865515a62a84221822f08cb4df4975422f95921f6c545936f0e4e4df47a78fb9045d110e55a8ac90fb629cc221871b0d2a1bdc1038a8b26de21848894443959e1d9c55a8a7307964dbc6a58c150d7a296206cc65501b21194221802d084e183c5a58a1916652d2e232865508862b5c5898ae7163a2c649958b290c5e2f6a50cc31310822d2c90b44438caa11942218ae115922b747608ae4888719542328b2908862cf44228a191ba72c44422887190e22a6250cc709157e453c54a4443888628625a5c14f188d286632a8b29263d154659495a488cb036423287db0cb619642a844659696195406c846515624b8458c8b0b0d0a2b5c9b98ae7111e28625a5c0d908ca1f6c32a8b290cb6)) (q (ReplayFast.packedGroup 6 0x1d360118eb30e9a2b545728b1d1586272454c474da7060f1c970874d15ae2b9c58c8a9b16162ac42bd830d1bed1d369c18b290e9a550c55e474da7062ca43a683692a862a4a3a6d3830c732ca443543c780de0f1c21486390f6e22f491f4639878e10a40118eb300de1d343ec80110c711d360118eb3078e10a45d6874d163a2b0c584892d14cd1d360118eb3078e10a45d6806f27061d344c28faf16322b145858a690d0a1d9c1718b7d06260f9c60a92190d422e646d38341018e0e7a60ac313097e1bfc4208221039230542b385690ff52df6a318a68930b008c75983c708522eb43a6898516f93056309850924760f125b6d40716d92eb603780230e56488403a8205097e166441d8daf19292df656b8ab50ce32b545458acf06d22d5a2ccc6a1043610ba221d38316524cbc56b43c78046232c3ec844310760f1c38e930f294e2ed21e3c4430b2a164c41f802311963acc594806f0c72053497890f3188e0f1c1e082fd038607241f594050ce2566c79e859912571d3458e959316111d367cf90d914d119c659487010e563cf42ccc671163a2a645168a808887008c46587d91cb61d348a1871d0d2a3a5c2219197094616623a6c02311961f6472d8eb3165201bc31c814d293e18746238f1d277e210449587010e561d3479e8bd7163924ae6d791dc8e9b2ca4380872b1e7a19c65eb94bc8c731f647d7808f002a004c8a28eb906d22d5c00e42cf8b1a2dc4007406f80de003c3ed8023171501be011806f08463bb2037c06f0ce22b9c5be87d71e6a0b3c34b878326890b3e037867115ce2df43eb8f35059a0b1c01188c3059e2ac45628a9b07fe18e42c68b0100fa2eb44958d030b9647ec75f85111a4a17b460a8a4d22ee1d348428cd7150524ae01186390ce201bc57382cf158a2ac454d830d07fe2df45d69363021a163449585cd01aa08b475f8d2509f2525453480471d062932495c2cf004619c4580806f15ce2b145588a9b07fe2df45d6810d0fae3cd497182cd058e0b44461858d0bda29348428a831f52264460a874d0ebe14441ce892a975b1f5c79a82d11c292df633882cf15622b1454d83ff004618e458e806f15ce1634580807d01022c645d68b7d021a2c4c345879f170a3f3c78e8c070b9a12ac26785ed149a4214541884f242e051461a86d903f229a43858ed6975b2c6458e858d00fa02045be8b1326c62ccc5c28fcf25b2301a5c2c01917092df62c6807d01022eb2167c671004601bc21388cb05920b3c7348b131bf22c64573858d0102396c31c8b1d15362df48a1899117b60fa43cc82af03ee563a5bece6926c62c745898df9163216340408e5b00fa2ccc5be4ce99ba6178c57d8a91157633a457c4dd395a22ad45458acf19d31c145b24c699542178c55347b18d2a4722338c0230ce218e4634953f19d204343d88b331cd63fec2c69383205a374c59385d50bce178c2e680eb1485335e81e8f7b19ae2ed2816c58d2a7e3ea4a9044dd83ea0d1a1cec5ed09ba097c12d839d03ea2ed47bd4ffba7062ad4761cb65151539ae011863919d219c4634810d0f6215426d7cd251d7e223c6d784ee8e9b1d348114c158fae232c46182cd182a4d126e9c07d26ae01e2674c0230c7231a43eb91cd0d3a568c16882cd0dfe1d743c184c1271531a601180810ce231a46b48ce904c623447358dd315a939ae01180810ce231a46b48ce904c62344307884523d62dd44358369157d368e5538a9107fe2aea6b4c58d0baa4c642e684b91f9d33a6634858d0ce201f40408023175b47343ed82d1175a333e7e78cc78982301a634c06f16522b2456e8ae518d23b045704c69959221148aa8ab7229e2a325bece45095647ea438c363168519c66348b7d004619c49f3863910e22cdc7308b3727ce2d6c57f4c6996fa008c33893e71cd221c457d8e6b1cc12f6e5da9346970b12e48fd4b7d804619c4734863910e22b445398ab5243a2b5259fc04702d124c657d870915fd18f65be81f700cd114e31e8d688493114c568415f86d22cfa037c5ab0046057c124863900de2e140168bdb27ba2afc4988aba97b709240af85ab170a00b4011863914312e16011815f0c7201bc1248871157e2aec56289319d822b0a438c4271dd918e63e68b8480df10dc12485ab02be2ca4037802d108a18e44388b108f6301f404087d70d2e1e0c7b39431289a4a44a30935f199d18e62d58b2902be0924037802d108a2dd420dc9c9152901be124815f0b562ca404080231bf2109c6348b0116262c7458c86711506331ca6b82cf19224924037870b088629a2037c427192249243388a83162637e458c879f145627ac1d084370b564cac158808111522f6c31e863900de24c42218a6905c6430c9d987f908361ec25edcdf917b62c62663cb13163a1e7c51589eb134e15ec5998b0b0ece331c31e863920a21fcca898be4998f2ccc5898b1d0b5650b2338c31307ce19c2634c4271bf2057c040802318d2535c1678c912492331c67487090e1a110c5334ce996221c542218a62998f09242d5898498d309242d5815f14332ca45998bd6911f3afc962467199d244bc5da44438e6e06dc987424995ae16ac0af8b2904922ad45dc84428493057c56b85ab165210dc30788330491057e2d58b29004647343ed8eb322aa0b4450c91c702be2af45628cef1585057e04085ab0fb6) (ReplayFast.packedGroup 6 0x21a632d809700fe01c42c68023097a1ea6a7491fa8cb701c4011858d012e13242e585d5278623449c194ab05eb163426482198bda172a077d519147a178c5214097812e008c03780710b1a086417a865b021a03bc0cd91c5180e17345da84cf29ee21a2077c02300de01c404b82f50cb604342c682191e6a231ca9f87a910d21a5c2768ba90da23cbc3d684a3094e0714aa491a127c618ac07791b890d3196c04b80231c5e2ccc9c180712a7e01bc2c682190f5a4d4a3a9c58d28023ea43a9950523411eb6076903e8f531d24811475599e62bea32dc02300de01c404b82f50b1a0864428869d25c610940cd85cd0baa5004ad3409780e21634011806f0432025c0a5c58d0336065cad08c06812f01bc0388f35004617143f088c711a2025c6b4858d0432196c42287551f9e3c74603814b0dde4aaca4883151e5d1d5632d884500de01c479a80230b8a1f8446388d1012e35a42c68219098e307c07694aa8cb701bc0388f35004617143f088c711a2025c2c682190e8e2a845458ab526de0da46678aa1061a131c3d68c1e8433004410c42f58b1a498c3c5827907d236e45ca82f51e86468204bc0710b1a01bc0118e5b012e0bd62148eaf002a468204bc02300de01c479a85c50fc2025c0a6858d0c3a4efc2e585d5183e03b462393e705da52aa04bcc89176e301a038c09700e20bd401687cf0d3a196c28b95250ec616fc93f465b812e01c401182f5005a01bc34e8755158a2a6c4288faf032e064497183fd0f9e2ac45738e2f0cb62c7428888690f522a0a434d401207a21a4a9e89af02fa032c43c47a995362b14970869d16760c347738ff7040e29a439586f68eab21443e794b48d031ea434044eb8392088217ac2f5159221145948a8d09d64f748a78ab68aa30754a3c44eb85ea025c0118e2f15ca2ca44c28ade85eb025c0388b2905ea1f3c27593dd0d2e2ea4ad344eb812e0bd43e780231c5e154217ac071012e01bc01182f509d604343aa869711451d5601180971c5e2862275c071012e01bc34e84eb0f06228ca4c908c89d7025c17a80231c5e2ca468980232a7e38bc4e48ac319de2af217ac023012e0bd4a9f806f00e238bc5948ab515160da42758b3d10dd196e99c88690c3913ae34e84eb0f0645b4a4c88a289d72a2c55a83690cb50bd601188ca80e3025c037802300e2064e1dd8faf171a10a40c9959e80e3025c17a884500e10eee3ea83bb1185064e0a69169032601dc3aa8c9080e3008c04b84eb00e21edc34b88bd0327064c5d044eb8046025c03888cb0d2e1e0c8fb875d29a619aa038c023012e2ca4717806f00e254da1ddc51717b24ddc9bd9263112a09e43af42f580de008c1dd87d5144227845c6814d22d20bd403b8b83166a389c0c943bb804601bcacf88cb1186278428b8bd926ee4dec30e8895077501c642887cf0d3a10a446180710a2e3f94a9284ea91c732dc0e0822690e321ac997887123d5219e546836314e920ce54c836315011da647f88fb11d626a407090da8dbf2bec6c88af88c1f031c86343c783e6181a04bcb2900460f1c04b93dd05da00b45dc95a485db23448af416182c24aea129c29d0509025e1e382ed005a025c4338b1c82c739e45b14097878e0bb40168a9b158a01bc01187e90836025c1ad8b3b06ce0d945418a4d14d20c4c1f392e5018e0d040fa81eb176a283204bc02300de0f1c176802d0fd2106c2a18ae715ae15ec5898a9b158a2c645808a2b13d6269c9958b2908a64ecc534816315060c4c1f3883307ce0c4c3cf8b6f04a63d1c36f860f1a5a056404b831125e64b5c47191da82c72c6458993b314d22c0456b802300de1fa420d8ac5145627ac4d381628c1f1e7c5d682531fc62d9c3f8876911d1058e426857b08a6150c3f480232a26058c3808b33122a0ff488983b3042a084c070907b05c20f5422241638af6544c182884d0f3e058c3074833966607e46d38341016a0e2c4cc47fd83f20e2c1a0460f8f3e1b7c96b441b8fc2567c7d742ed85da2b2456e8a8d19ca2ada176c41b1652183c3fe8a9910660bb23fec60f003e2cdc1b488331585183e55a8ad515160da441987fc88370f1c5948c150c1e2f5c384841b157d183e3f4860e982b4cec5644bad85c21dac3f949159196157c48a861f176a34c4a53849725dd24565c1861924222eb20b1d0cf187a15ec229840716ce058c3b4891482c7433c61e87f30fe2058c5f24bada3fe2e660a38c348d0308548ca43c780de008c1e388d1118e31bc212928b16fe451400a868096fb1d9c3d18ddc930b1c3c59347fda7ce21aa02ec037006601744e7474d889205843d1910a878f008c7598b29078e2b5458e8ac322a22a621e3c02300de0f1ca0b874d0ffa26145628a9b17322cec1b28a8316fa29a25ccc985078e2b1454d802300de505c3a687fd25c22e645588695175a1c7437d84bb109e20fc30381f303a61b4c3cc8286975b2a6c1ff919897332ac456283ff15062e647fb8a68930b008c03783c7282e1d343fe8985166e2df45a04985930a211431c49a9920e239407089a88ffb1a5400880130e3a1ff25bec6950e3e06dc8778b7d26012e6634a871f036e4c040a08c352a9653724c2c74d0d2a0f1c0119417165201bc4f08ab515160da44c293e710de1c0438a8a591d0e06dc8778bbb0c322df60a08c34930b2ad454583690c71))) (q (q (ReplayFast.packedGroup 6 0x2bdc5818a19950a293c22c8ad889032a145598a19158e0f2c183848115b128665428ab3060e236c9ff800f15b230cc9d34a0d953a2b1c52780f5222e2aca4f0cfef178126a645d88bd03411e1634b87850dae07ec0f991e50a62019a4acc95915a2298c38a94ac92b33b0449c487186de2d5a117c62f00464e8c11793c690d3081c37e422f935221a41178a9915fe2b5442285e317ae21ac380835b06c60dbc1b68a811496299c8c181f910e22e3a117c02310d226a4117884515b24e8c3178f4c845f18bc01193a31432278438a87090e0208bc1f88959141a2ca4510495994c607e41c292cf0682460c052883d19ce2562510c023141a3eb4a65886b0d2a0d6c8c1907110e31a541f88e871e324b3c0db920d0bee20fc9e2422f93c208bc5948a0d1262178c59e422f80464e8c4f087010e121c54510822f10e22cf2117c62f141a37545698a7f045e2b8a510c023162a29ac34a8a21070a49da510c023141a2ba456c9389003d278631780232746278450ccfb71539278601189e1265e2ca4506828b272654641ad836d1432178c51e8b3f14b128665218b3f14bd283634a871d12b5278699789e10bc63c4c9c949e199a229e24adc02312b526a6317802327464f1c31780231352286459980230c5e4e8c5068b3313c1286658f8b171afa2c424d4c8690c5e008c9d189a9163e2c5c54c8b0915fe221c50c871314ce288432b865309821bac66a8ba69443008c58f8ad50c5e3eb457289f5155e0f841178a8106260e147be8ca50cd230c40fa81eb1b722ed448e8b6d0a7a324a50cd4ad15a926a63178023274626a44f080230c5e4e8c506cdd5122927860118b03295a2b624d4c70f135127266ea8a7e930b210c9c948698c5e008c9d18869130a008c31793a3139221146508ad8939318bc4f0495b8ca6130414d48a395b24994581486990d2008c47087b690d318bc01188a30c5e008c4e4895b10d127866508023153a2b1c9a0914e93934e8c4d4cd5d1619256e9d1870f219521a631780232746432c9c18023274621a43178dd512b5266677e8f28930b3284590495b80462e2248acad315fa52b458c486990d22a5a451cb1f162e2b0c9b68a9890d32c645b28ac08f53350c6ea8b20873b2a2451d830d07391e061b38a4c8ea71e047ca88108ddf07ec36946eb802a3b1232dc71f21dd149e51c8d3714dd144e1bf8c0a89271f6c46144658d2a213a21fc70d245910c60d78ed28837108ca0a43bb8d16380a17ac70124590bb62328ae48327287451d41678baa3a920a5c57b1bed025e2df875c80e31ca46dd406fa7e2329a011c071001e008c4668b8b118e31bc3e7814b032e01bc38d869520522dec9808dcf188901be0a5809700e2003c0118b8b0f9e233463788c71d6601bc2c9859500ee15bc17a86291a2a15dc900406f804601c446688c70296065c9dc8097001e2e2c3e78c6f1d66288c03784310926187475f8ced2401052e04b8071001e008c4668c6f1d66288c037801100b2004c9f486550e4e223c37d883b1fa9025e038800f00462e2c3e788cd18de231c3778bb70dd6065c43d84cf012e34145da9300812f01c451184ab0046149c46688c7001e2e2c3e78bb702961bac43d85d5032e56842bc906b012e0ff43ce8eb303260954176816685eb227445094c52671059e5448a991526059c51b908514da33b47868a5285db21f41ad830d05da21249b342ed85da0c3443e835b073a0bd4758439da22a2ada17ad1171c9a33b48948a5a85db28fc5248fb91489095656e8a912ab22aea0c9caa3150e3c1c6b08a3882c73c3452a4097aaa22a82038c16300e2064c04b85170cb5025e0c98163012e2c04038806f00463ebc5588a9b04aa301c8f780ed033614645268f352a7e1d4c562843f150509565588a9b04aa04347d7858d0a4e2b141ff82ed2ae22a0c3d6908514990bb6255825526c62c4c7178b0b16661a0c6ec8ab10a4e2b1454d8255292a29a41ff810d1f5e163479a88c3033647142e68bb50c5222542f69063149a089c1b381a9073a0b6422442559f5e21440cd8cc68327058c0388023032647c446188d104a9064e04b802300e201bc7d7814b118e23445628f350b8a1f8458e8b01153605fc56b89eb134e16343d684c1149a301c2f283670352035404a86170c3e2ed414681010cfe041c9494163812e2a6c58080710b1a01bc011819305da2b140b182f52286106c43483bb180e4d8c06a87a90a12144c2af923b29b250a479a8db9029e0ff4142942507662a0a3d4c58d10d201fc30e814f23f5106e038858d2286008c037809702c6064c7d78e5b083605344c8861d17b62eec6824163919e058a17ac1930b1a228c603895b0f523ebc06a82ed158a2b5c2c682f5149a02548f4861d0c2e14245da94251229256e06a82ed158a2b5c214814d01da311c526891592e22a0a451c193114612f420d48a38b1a13242638faf029a3c723c8c791102521e634a87190de9098e5458ad1156a2b3c1b48eaa812f098c9ee809700e2008c43c8255a3e2095243cc26327ba025c0388023179a01fc2c6806f22860eec4348c070b9617545c285ed23f650a404a8b83176a18a4a12957e90d316342b1855b25fa3cd21ddc4c90fb23632131c09700e2008c13185170776196e25e91ee84c7196c04b807100462f3403f806f10d247c4131895b1e69) (ReplayFast.packedGroup 6 0x17c40748391008e1344055873709ce136c0ab8ba100ce031c08d93090b8e4784116415787e20e440ab8cf72a3a0c5c3ff85710a62524a0abc2490e020fc42ea8391018e046c2e387ff02ae0bac23582d5059a108c7f785070d4647f20abc0c70b8e1ffc08d938304920fc42ea8391044e0b9425b86610cc632941a0825702ae20f441f81a108b6403a331c249096e3fbc03f87e500ca1c04126846b083e141c4d7850f24dd141e9c1932b122a4cbca728b2085cb031c2e387ff023601941f885d5072200540a985070ae252cc12682e508d515c641e883f09290b9605a83f10722093419b847511a210d412186bf175236dc9e740ab89120e4402380ab05e20bac033848f018e171c3ff8bb709423804279848d05ca210225bc8d1084a11ba172c33705c9123e1f880e90722011c67b8f5d2a3a0c5c0d784b70ffd02ae2688489021e17b42f885d501d20e44023825f196e081c0ea81f903ea07ac033857119ee3d74234883d107e0c5c0d7848f00f20b4c1658fad258612ac8fe80ab16664cac7f792ff122a1ea49394571996e07ac1c8804704be0fc4087811b175a089a2a3c0c70ffd13461f8848907220bdc39e8bb918fa53f48a085370c5912de2508015096e2f6a247c10f0bda11a404082d305a20a2c465448981d20e4406581b11eb911a61c8804711c6097a08cc1f505e232da087c0e9170e06bc02383910252031c26883f10b8e1ffc08c8469021e019c0fa82f1196e1cac39f8c310492301c3334469897212dc145c663004619a208cc047072203a409480c709a2171c3ff83f1170e06bc23484bb096e005417580ab023246f41688c3e8157008c05591f9051607d4172411981d2011c1c88129018e13442e387ff170e06bc25b801505d612e425d84ab0232108c02f8fef0a8e36d459492731652569459090c9163904660748047072204a406384d10b8e1ffc247848d1e4e011c1c880e90252031c26885c70ffe12e45c381af096e005417583f10232236c59488d11fde12ec974848f091612ac65b82570e021cdc10382d305964e0c3b1891525fe49ccaa18e45162511a6023839101d204a406384d10b8e1ffc1f885d1021e019c0fa930925e620f41788cb70e56089c165873d055e011c11382d3059602048fe95811b1e4ba465b87010e6e1cfc976410f894213d4278873d0ae2560429b88a481d3043c07480eb01da13442e3803b0972163c8fd810f091211a439f824901d2134407585c7007612e460380ed008e199c618c0810aae089c278930928b1301e1f888d11b2a2e7e44f84d78a7e18b2268c3910196110e0d88f4481ef2c745898b9f163103a60878391008e03a48c980f70212301a124c023051503a6234873f0e6e4e0c96a873d0912043c1c8804700fe03a40cd81af033a3d1405a80cb1862134426b84cb0916110c1248c471652187c0868ba90b450926594824915ad110e0cd822d25aa51942a0938326561c041f88d95188e26bc235930526e20934979830308862ea441c4c31833608b42e39429094213c45dbc5370a720fc44524ba98afa15ec56d45c783d60c541f892f288d312240878391008e11a403f80ed2af2171c00d8e108b8f11a40878391035e3d14023848901962edc27a807f01da0b9468f83371b9511a6087839119222ea42348c89097a30c2234c10f175212241c8804705d632dc12f81eb08d203ac25c85c70b924682648c489021e0e4402380c7019604246489429176e13d425c80f69923006c0f5918319be004c07b84bd1bdd2edea1484a107da019c1788bb68913043c1c880470e56458460f8c91191212fc5d484f709ea031ca1485590946122463680f699231cac1c8804722c2043c074819b035e01dc7a284bb019613dc27a8535045b0fb4a8d8066821f043c03f83f10459043e1c8810f0bda30c660380f6983f0874175825e845b043c116872b0722011c8b0811106922eb464480e9033601dc942846b097608ec37d4c15897e2f6e2b884f2845b08b41c8810f0bda04441f888d108de1094ac880f6845b0e44087822d07e20d22116c391021e17b460f8c1507da33dc18b80f703363ad4126822d17b5307e41e8cf6982b07ac60a803b0bda043c1c8804707e233dc41f80f703363ad4126822d258530560878391180f0c5c67b4bdb8bda4b540f581f503f217c4995810f022217541c8804707da019c5d68bb702fa0bdc599888f17b613cc24b84a9003203dc03f819b0fca11bc5d78c47112a49ba5edc5ed0aee01fc07b831727a52ede8a98bad810201f4175825f00be11aa5d4c391008e3d1427b84f5036214d45d0c3ed257e019a116c391008e08b407584bd097203b401d8ce1191108b61c88047045a097c65b81c108d3089c040807d174108b61c882f705d62eb42318469259e54748d38f4516662ea42ea883f062e0c4c7d1803f091612dc11687e51fde3f3448a95a5164235f45894bad8722011c5d48317062a0b9407b8333033606bc2374ba9872233da464c0230cc623225d0c4cb003203da5c7c0e9035e3d725c6c6951d252e2658f8b8926fa4cf25c4cac7163e2b645358b21108a1c54a454b8385f20b0c16383be85932dbc36882c909c2203a5b7d56d0da12db646c800a96c715f457b4b3787e2236c44f4b3587262cd407a8ac7071a2a1454e830515b20e5c5278e4f15652cd61c683971443)) (q (ReplayFast.packedGroup 6 0x4de444f49919322305c76a928a982f264401186bb228a004c00a80112266438c4de895d136318c488649918e72016400a8013002200e44d8899117f242a24d8c73b183126464c880f50d76004c00a8011137a44cc871866712ba18846f0928b0bd64b424c8c013002a00444de8945228a426c1af830511be00fc4c885c70e42253443e81e3072a378c4ae4991a28a4a7c208909b06be0c1442d8bc90125201e43a90908dd7004c00a8011137a1bac94585d721c5166e2cd83288dd7201c37580150baa004400989911efe16349688ed50ccd201e4d880150baa00440098991100e00fc01c8c8900b21fa460b90e30bca25748488beb0d7a1ccc1ca838f0126426c4a6808f228a42a410782e31bf3078c1194c17802a1754008801313223dfc2c692d10072322487186670bca3b6c837895c936300542ea8011002626447bf858d25a20d6c8a286671db6023c7918365213526467d78013002a00444d8480780260054008880713623eba403c7010baa004c00a8011007e00e484885d500260054008803f0e02438c4038c891cba003c4de86670bae174494548078e0217540098015002200fc01c80590dfa305c4c8887b100e1c0400a80110026514260bc01100b2004c6448015007e1754380958714121bea4d8c9bd0bc6438a4a4d32f0e020d6c00a8013002200e402c89b101262dd438686eb182e25224d8c70106b60054009801100720164a1b8949259a097400e89b1226a42a26f9c78d1b593766030827923f9374e46e8f1a9b9721143c68b3c9b7342442ac84f6807703b40758fa7007536de2e4819d1eb136d66ca8b3709af3c0c26b4daf83c21aca6d4c4c11c36400c2ac829a9b1f1a545a683e5a3b21bea0e8c83d07ca4ea43ef83c522321d3c0e84d69a002425407692969ac30fc43c68f8c9abb14ec9f8862c9a872a745748ad91be6293a694cf5f22f6419a68fca13004628ba689c63b0c622a740118a8e9a172a5454e935b1a071e9474c4cf38c8a53c2663ca9d15660c346634cef8d3a3a5a1e7c3cf1b5133867028a3c99bf47443ad4cd792522baa668ce05149d1b7655d86dd1521333e9ef8aba998f246c5638a9d15d2293c7cc9114992b1a84a4f953300f64882403c80709ed30c634f848322912f6e55a8a3d15b240c4550447388e617ac02d4bb795162b644c08aca8dbb439462c44738dba11cc18988d922d60f9c44f8c7d27e205bc77944738e422fe45db937d25d64c6c6bd8fef06b62f6c239958d15b911ce5ed8fef25d6246c2398c3099232b7c4248ac898632a8c5e08a8688e74bac1ce8fef08e62f04603cd0b15392f6e51b8a4f148628ec51f8ff31991095612a8aa6976f4c6c4714ba98c8a401a5c7d0770046238a5b9c3c5077e065c7a44b5995162b2456c8f4f14022b2a471c8e317522b2248dd02522e250fa48ccc5b27de0d6248acac9147a23be4718bc090172a3c2058ab88dbb1b740f987ec8dbb1b74390880a91c72ea478f480b894612ec74386628f5328fc56e8e05156d1bc68b88c5a8dbb1a543909197062e1b7446c887b0cc6133c48c46638d2a451c43c45c790f21f1c32a450790b622c226dc6f710264cc411044d182e606340da44b5952218d454743b5a70a0ed442d8a9915122a1c3d08d2889433fcc5a3848f96e650fc45843b388160eca244c88711122bc222ec0dd10c2177c733445b8ee23882227d18d15ad10d657f8afb15d6439c6438b02859b2b3c576862115f10a0e394887c84072a8c5438a6f1eaa28e20a5d1d30a3904660ce828a800b23bc4a0857b20be16cc48d80050969043eab993b4807b011c1c88c1f021e17542f6803c821f13dca8f84bb251900f608c80470722307c055810f040601640d7803d05e232dc1548474807b011c1c88c1f0156043c1018059032e067c212841f02323d84074803d10761a7c34e8f1d0295095e29d862c82973fbc9708ca11e7500f6055810f008e0e4460f820300b2107c141819b035e048c0cb819f084a04647b0938301d2052c01e817909763e84447879d0c323fbc1fe92e104ad052e6e28197033e4b841fe80d10032029c16686f5095647f40a583b91fde2ed48e2414ba7062b5c5858ae71562052c58c43b9a70245fc91b42cda5c24e0c3ce86f3111e13cc68a86190599080e12f825d05e2080a087c695021e0b9621283bc821f55cc0238391183e043c910841f05c9043eab98047045a04640748391183e3a541dc84f3094e019c01e825f089e2ffa01ec059021e00f21dcc391008e1bcc5ac825f083e0bc4172c047045a1a541c88c1f086a06bc0cd812300ee03140ab42cd9fde095e45b8b21271221aa08cc0e9008e0e4460f80ab08b6117412f8cb700b2547c0cd841f084a067c0cb85d50be217b4091822b0232080c34a8157021e36c4116c4bb094613ca0abc067186a3c5208cc06500c207dc0688019014e416c27984ab0de21bcc8fe851d1e1218747f79381246e32848bf8b2081d3011c1c88c1f05ee4b3465b8059035e03a415488dd08e903a602380ab05ee0e449668cb7043603a40d780670406043c6d884bb094613cc08c843108ea066c0bb81228233202c5c6410f872203145c740e980c601942ba8203094e323c1dc84f281571224074806701560e44023872b22c2307c5db848f018e1ffc25d84a109e503a6055872b023102ae244810f0bda) (q (ReplayFast.packedGroup 6 0x25769f58a5a92932b6c56e8fef25d62b243d4c6210f5115561f38313116e01bc4a480170aaa0d041a181fb29c6029c65886be8aab0f9c18988b712c6233403789651fde25244d889c10032005c43a895d0aaa363c1fe84650162311a4d8cb0315ee293c2c185df262125264b188cd12ca3fbc45b89490d860ff42aa8b0315ee293c0d485df1c6a2b624b2c963119a03d2361c06f002e0c4c1f38c4701464ebc699455599ae24a45208acb227e2a3a0e8ca4915e2496c54b406f92c6236446688db116e0c4c1f3806f19261b0c4a481d106820d0c06694e31e060f1488c8e470e9e1d2c140896507fa288c2198f7d0336155443988410b1e12347d089bc8aab26c42aa89bd886a2b7456d8a8d13022ba221acfef11c64bac21a955d137a282221ad35b086928265658a8b1e9e28024dec9bd12522a3a4ded13f125229024aeca47137a2c522aac58f0b9907464b186c3144601bc64988d9119a236c45b831307ce0e348bd887510ee25741a38ca729c6018c0308f03078a44640e8874b0502088442086f712ca163c2438554937b2b845688a95227e2bea4dac8890f4a2bca4aec31307ce0aac69781ff23160f145b9895d0036071c0cb80631e0610cc3b180810a351b0e4b1831307ce26d41a188770d8526d60378c930f321e0c1f383131382288c3b2896311b2233446d88b729c60f1488c8e470d7e0ff400d81c908662f3c0cd859717d64d6c4da89bd158e2c7c58d8bb114d526f6244937e936b2c545778a95168e222428346c3916e0f9c18989c1009201bc64989630686369c43a81f30d9e1b144b28841091a13d2037c963119a22dc18983e7112a03d4914806f03860a744b289b502f226441a1869910ea1b0c36849b592ca033403383431a6614ec43a955e92c726d45118962936b0f9c44f88a10a7e24cc18980171322406c03390f1014648524c8c06102f234ca4b1c3e7113e228429f8933062648a4150806700de05e40e18d32916f0c4c1f3838f06820d0c51180cb018e257414e8067116e227c29f88a0916f0c4c1f3838f0686031c1a08a23019625740e18965053a019c46d88cd116e258c7f78f09132201f414289af0a1e1a8c3ad879d115e2094444880a93630f448348d2e93230c4c0a991190866391a4b2c07b00f201dc00e496386260e3c1a180c70196288c2f7896300f601dc33392d092c70c4c2c7884114121a8c07681530d7d22de466831307ce0e3c1a08a230686032c063895d038622dc4b1929b10821a647918d2e92bb0c4c1f3895c916f2334581838f07ce288c57b8ad90c420c4c1a180b515d24c0c45b89c11c3a2c3245bc8db119a236418983e7071e0d0c06380cb14460d045c489af192648a4316853b038634bc4b186990e661b42412c8b7104a22d24a4c8d9119a236c55d8ac71292288c55c863511124df455f8c031d512576921918a929b0a148c5494987ce236c55d88cd158e252451d494b9fd242424a4cabd0626288c55a8ab90c4221242f286350afa19d42b4859f0b46125c05a834322f6251643a887709f124ce18983e7113e22845ff8c350f3205bc9f881f30d7d201e4668389166e0fc46ca81e70dd51ffe61a86cb29a11bae375846f118e05d47ec46eb884a108c7b18475054e0bea372c8d51cda39bc8ae801c8d7718d483040939eca2b3a047c747216d01663c18697172d005638f805880270a9c17e4011802a004c00889bd002a004c00889b5003a3ebc049808f0dd645422e3cc350f321e0c1f58f56812700747d780930dd6252400e8faf01261bac43541b58afa2872049c01d1f5e00540098011108e1ffc85440598d2a1bea00ec01d21c500fe42e86e480732224679401d80b2004c00a8011007e00e400e80930e4e06d200ec05900260054008803f007200740dac1b52121007600e81b58b8e008c35d8013002a00444de85f112ba06d494586310dd6201a00ec01500260044399894d0e7e426c36d85c7036a0a2c02c88cd17161f844998d150026004400a8059003a227445091651fa21d941e490a91a96023a499c03f0072252c27887891b49201e7f889b48b8f004c008801500b2007494f880701261e940088013002a016440385c70125201e393928e8b8f06d4945929f10b218ec36d88af002a004c0088889001e24ca0dac5eb0026005400885c7036a26d22e3c013002a004401f8c890ba2438c2e3808f1efe163435d89bd0c4218bc37580390cf2068c0d4812b12b906d60098015002200fc02c8039100e004c00a801121c63dfc2c686bb137a18842bc81b522720e344ae8a1d215106d61ad8013002a00446448059003a171c0478f7f0b1a20fc01c909b05c626448548399128a06d4092494581a205e40bb88a0836b068c0da8eeb12ca11240b990fd128926462e3808f0026004400a803f191217448718f7f0b1a1aec4de86210c5e1bac7188e0512b9171e00a801100263dfc2c686bb137a171c87188d5204231944ae84592151171e00a801100263dfc2c6803f1912199c2e8405980b245149458013002a004487189bd0b8e17c44d8895c8b8f004c00a8011007e00e487187391322023c8a28def0b8e003c72e86bb13024a7a02cc73900260054008803f191201645f585eb001e174472e8666936344fc94f802313621aea700c6311781306636c887d0672227a60bc78d109a167c24b86d903aa) (ReplayFast.packedGroup 6 0x263434e8995033e01d25e7ca2311c64ff47418e81111231645e74e8394ee2bac50e8a409cf32bdc2be93fc9cd731c44a48e5d8852109c008494998e2231c922865f002123be51183bb1ec2344451e92eb151623bc56443bb94460eec5668acb0c62344456443bb8c5e288c037861f1292230c46382d5085200443ec87d51a22238c9748e5d15d6439c53c8a9115f62bf442683ba9cbb238c8058a1d1ec229043188a3e9c9f11645274949944634447f748b594460e4c1f08f4b11b614fc9388c330c5a0ff4210817526b611d417b8e4f116a2bdc72e8948916b288c46d8c331e9614fc1f0927107fa10849ad83930c5a05d423a82f71c9e22d45818aff21ce1e9445c83931cb922d651188db1e9614fc1f0927108420e4c45a8e5d9e463fba45ac2431cba288c03788db18663d2c29f83e124e20ff421083930c5a05d423a82f708b22a1485188891169397651188db18663d2c29f83e124e20ff4210935b072618b40ba847505ee393c72e8a4b149e1e947654e5d91b63d82727cafb15de3a8458a4a1fa482236c50f43dd87820f74725c16f00cd38be1f0880d1e96236c44d878924e1389e18291789b6f0a04a7d4d9f884a108c0084d0f8d42087c7eb86f697d7173c6db85ca9743293c3d08a4881df03bca154815902a00424e2c6950e3a21c24ccc2ab03fd21c66258f588d6b1a743e78beb1acd19863308aec8a8f18d456644b78d6a265a246c41f077d0ee63e887d300210cde20f8010849b02ac079423b907a1a7c350854719ed03ce1f8838501e60cdc725887101e60fc41c2899906924b3c1a1951d107a0c4c64580770a7e541c5d08175183a11d478182eb049a08ec24686fb096e12ac7f78e2f25c217841dc499981e64a24645487190e21cac07983f1070a322c29f928906920d0ca8e8ba1107a4aac0ba86fb047611d2438c0f307e20e1419bc31719ee0d0406482ab00ce14fc64540f38e5603ca122c5950b2601da0d6ca8f0c422a42079c8dd11a20fc41c280f3035a09147ce8337107a0c5c72d92ab053601fc62589c4866f0fc41c28f9d11ba23447258cf710825614a71869f21e250a4166862f274626646508b1f1642293c4388a9c859b13042e94245870a20ec41f8591241a33dc78180cc835b22541f883850d3a26bc0d680c9048a0d0442081eb0b1e343a122c9af112a06b40b880c9016a1a748b1878311ba392c1f88385107e0c5418983371a1e4aaca84848d0dea1bec03f8749092a125c11f846b048a42442ea82cc964f3fcc45742cda7060b3422793e0859b2c9c66b85a10b4a0b342be86618e1e2bca11fc19f1b3d06b634e9163135e0fc41c283490686547418983171a1e4aac24686fb035a08ec71340f3912a23744688e4b07e20e142f093691cba1a744d7878322c603cc1a483432a3a0c4c18b8d0f091a06b40be8197028211ac7f78e2f04761bec25583b881e7392c72e869d22c626bc4689369112a0e140b580c902e208fc41f831506260cdc68780f32a1219847f78e2f1cd63fcc2468c99034117ce8bf93bd10d5123634e8011276e447a11fce5d135e032434e8e4f1c9617cc46e83f1070a0d0442081eb1a1e121c24686f50df61f4411f857709f1397672788dd11a20fc41c28e5d1cf21a549064e799d0e128c72d4e6b949e2a745748ad906de007a72ecf03240a1e6a727ce4b0f2e1e2429c85330a7a018c2f988d126d2178444a88dd07e20e1427784ab0976396c67b834129c603340f580a721e2186c7274e5b907a0c5418b94ba9c9f3fbc1dc8e2e9c971ca403dc8db185901e63d08b1c80ef01dc03d8079002138d641f883d0046234428f8fc7118538be5908af515362ac4573864513e9389e0be819708d53886920841f08e138763e487c700213856445889115d2008c56d4e118d0653e26f7c8a91fde3fd26d9c69d1f89352e50e8a749a672bb43888a5c99e7197432f84c1174e004266bcacf0e1e2b5265cc5e910d5329e3c68cb899133fbc4fa4c45956a178c55d4c03958e008c55c4beb8b7e1d8a5e7cab70c7648c25cbc38b008e1cdc0fc94c9230605a468683170946465a5c4c65f0cba00424e0c033006a40144df42bf915e0afc45949bd8e6a11424dac421113526c634b878312cb227436889638a76311243aca4b1ec2299a361d50d15a90ba61748ade8aab388c4628565118d10d61c48c1280df21d436183fd12c615544b2806f11b2233446d88b706260f9c4d894e3014e028488c843508663df49b2494990ae20944da88b2886b1b6c21a894890eb155436d896500de005c4b188d9119a236c45b831307ce270402489bd1712446472382a10f061a5c65880a7068621d443b84330da201fc87c4b8992ca258c45b83e706262704024806f0286028c61a8343192621d443b862d0a6e14ec27c49bd916e0f9c18989c100922594037801712c616444208cb10542050c0518c350686369c649887510ee1b1c316853709f10a8618983e7078a1afc03082a08aab25940378963119a236c45b83130aaa164442089bd0d2a2afc5238b1515a22bec57781a91c9526f62aa831300de16444208965002e22dc1f389b1016a538c06483c505421afc4d7869d1926291c5688afb160a2bbc30f85e51b650a8603282a10c5a324a4d8c96500de005c18983e71a660194030862d2ad115564b28963119a236c45b85551291))))) (q (q (q (ReplayFast.packedGroup 6 0x2b345458ab5001e2b2c40e8a3d1eca2b2468888cd1d06316450c4f65904238025acc00f0726236c4de8f230b3a4bac5ac4f5991b63cda0b4c38d0e6a05a4545800f1e462b240238a3d159611745664f578b2221027aad41b15160dac793c8231036357a504c313062e479424280768ca311bc23a82c705f5025e04b8a0908ce4f6c81e889f0ca245940378aa120361e2c9ed8f271ea705e41c491e29e4f4f6c5658f271e772b34410908902ce41ac5648a3d1c022a2a233c6970f062ffc44e817b00ce0aa485640979412233446c88db15b22b5455a84670f3a1e94568869d0e4e400c37b86f509763cec9ed8b2b09da1e0c0fb8f29012d3cee5668ac90c76206c79d446791b62ad44668ad91036119c3c18f5327b53ca67ab8697144648ec28d866b0abe0eec9c7446791b62ad44668ad91412206c7aa93db0d2e1ccc27686d109463ca47ab846723a6146c07a8aa09eaf1a5c3b0945713ca48ec1dd866a9e53233456c881b103a003c7948aca9eab206c7a9c06f1e9b38cc5504f3b80de41845504f358e52409a794ce83115d3a163c4889d00b32f4c29d805894131e24504869727b62cdc0378aa11d0a3c9e5688a8b156a27b452c838d1e461af4aa84f1f9d06562a504c06300ca3c749ed8e85001e3c7c676838d1e461af44668c9125d6282456c4f1f9d0a018c0328f1d27b61e2459b8ab500de2a845688fc914b13c7639981569e3718d42fc4b278c6a2c9a742c81b103a3a1438d8f6713621e743e788db15b22ad46088a8a9d0b1e2440d93db00de2cdc5508ab51d0a14445e98acb119a3a0cabd4e858f122cdc55a806f15421a7440d881d0eb61e743e78e8515b13ab638d8eac86370c6c03b47c39b06157c3ae46ed8036005c6d886ed0da51f063e087c300213c5638388ff20da4492779cb0327fe2bdc31085ab11b61ccc07d8c2d20b9341638e8d0d1a0a1a5446d8f3727fe210461690891cfe07f2776c5912b091fc638187a728221fc2494c92915c93bae2f585910b993b6e18983c49daf18d445c4ed38e0a4e4a765c83b1d8b1d742af876097371f445cd4eb99076163c2c68eb78eba1d8c299851a8b2316442c780769d63304455d4eaf8b6616dc3188f909d270b8c38882329b7336e46684e79958e06a42f28fef0cf133465c78cd115d136e654287e909021c9c9be85eb098201246b98db90de933466a18a0d1fdd132e3108af689032b6459a8cd10996003c07a8f330901132e7918b8f19a22a145818af71fde18842658ac711b63d848234cd18e7e0e347918ae919a20a0c7b08885149e2a742ea8b8f001e2782668cad911b60e347918ae919a23fbc0178f33141933461c68f2315d22c0c2eb857b11b62b1c757800f15ee188435e8cd0899710dc757800f1e463c145748e791d263d8446c8ea70be2011c39f932d1ea6006475b807f0996424273ccaf71606188473c4eaf9e663c8c6a14e93a6062cd47914e83919a2b3431a8ad88d03217c3404c17982e2a14729c8cd1a21338618d8e52982f466c5118ce1182e18d40378a7699c301bc5384c1799c222d61c68f228777288c30f806f116a0eec4668c1714e629e453b8a71150a18d4670c6bd1c2628d260bc3bb119a305c5818ce110b62a42670cc17144622d41dd88d9119a26346708e0595762c0c57f8aeb21ce12d420588b10f3a3be43d2901f15f533865118c1715d60eec4668b0321ce22d48604c17982e263451183bb119a236445a861f19c2393c7028e831572384c5204e839446187c03788b5077623644c68c1719c223347278e050afa287451d81b5911231640da4e4f9c9e2bda702c62f0c6a2bcc5208e0515de28742bc8b709c0b02fc31a85e5109a1e9440585a310ae20bc4584ce18366263260bca2315960eec4668ad9116a303e55a8acd13022a2a4c6ca230776233445a806f0c3e3fbc47186bd25d64ff4477898d156a3384566498d9fde3a0caaa9275125206d4205896e91df4bac51a845394f23814538441795862bcc4c08b1e832f0f141df819708650eee037861f1a2223bc1dd8f611d010eee4778a230c3e01bc45a83bb02fe344439d8417036a288c037896f08a62b6c53a866d88b228fa229ca2300de114c51a845d14ed114e4308a2300de45bc97588e30c3e0e844268305221a303c52089f313662604823898d1492305c522864b08a62234426859f093a168ca89826f0cda04e41929475124526363be87bf113e203c2ba923a92df2adc544910d1475105eab3817e836b2a3c53681b5146d05fe688817f152205fc477806f0c3e3d8451b8a6d1bea2a320bfcf611a22105c47783bb116a288c037861f11c64bac7408bcf146a28ec5208981208e1cfc511806f146a0c144f9896f147e187c4718e81131a4bac974887d06b605fc1fe8429084e00442a18d4ba8664b5a0bfca2313e625bc5258a3f00de28d430f88e31d02263497592e9118e23142b2879d051605fca9789b1148a1c0c2d884b1095e352a5e2cbc50b85352ea7580bb175646525e7cbc11a952636523910d15c1105e47783bb116a288c037861f0e520a0c1cb8d11179e263474988c5118e49143ec828b0332105c18c8ea99cfe2f4220bd2f1082e1a7c25d883f0df6403c123862d247615dc1168ea19e06227a749c429084e00443ec8599255e31bc2b08557040a36341238d1509e5263639487cf1d7a) (ReplayFast.packedGroup 6 0x30d43658cf485b7227c4508c350d964fc2164c8d10e42227c36584da84d3015c9f383f110c64e0c1f38aa10266025c56887371fbd04ce1648ab500ae218c9c181330f1a2b543c18ad30eca025c568826917622962134c2c900ae218c9c1813327ce1e5c81e80971b9607e48c08b3907160bf2099c2c900ae218c9c193e702661334368826904da2b6456682db1542324c5da853b1596019c0b78c4707fa53fa16dc057156a4f9c4319383099a09b456c86d303e61b441d0840505b655c4a2b91f30946146c2af808112f10b6e04b93f284d30b2455a805727ce218c9c1813321de29641bf809715a2208c40d826917922a2a134c05727ce218c9c18133099a43bc52c82c907fa015c04b8ad10e1a218c9c193e7103e2a2c9b7913d15421e7436183e71926391c7b38e4a82670b2404b805710c64e0c9f3859712b22b641368b3d00ae4f9c43193830592165c4ac8ad904da04cc1fe8697012e2b44361881f26de09a4550426d9b3236b4467903d0a7614dc36c81f921f509a686383e71c8e028c1368da682670b242cb895915b2008c565805710c64e0c34b8ad327ce0b6c1e4903d0a4604cc1f38aa08267208c40e83a7074a09a409942db80ae218c9c18697012e2b443618b3d0592165c4ac8ad900464f9c45282db1aba1b6216dc09715a2015c431938327ce207c136c1f914b244f454541359aba2292099c26b04da015c04b8b3d15aa2b444c38a0b1396206c09a813305b623ec48384ad1c89256604b8ad100ae218c9c1869715a61ebc55a93e7103625646498f4c92b32b3404b8ad115a61ebc4ac459780ae218c9c18697218e20ec1648ab527ce019403081fb07ee3dec1a380c70146028451e86f90b2e2b6237cc0230c59165e566861f19e218b4317863b2b421be2164c09700ae218c9c193e707e2165c5668d61113e229456a88d115b22dbc34b8ad3186e07ec1644c37812e2b443d2895980ae20744ac4b6f80ae218c9c193e7012e2b442cb8d6115aa0fc444f88d115b21e944528acd103a13344accbb51d162b2a2cbc05727ce218c9c187990f2e3ffc51e8783012e1e346e58acd01de136c0fc8d8914b1136e56a8ad307e20b261a08a8b070a256204bc05710c64e0c9f3809715aa0b2455a83f10b2e09343cb8c350f32296438a8a5910c6136c1c38fff01960c5418b8349151601dc365836d23ba21bc9558b288b2f015c4319383171a025c56a805710c64e0c9f382c90b2e2ad23c2c4a500ed136e43184da8b2f1a5432d8a590e2a0fc443188a50a761c7425184cd0da607cc03b831715163ffc1b682fd81de21ba164c05710c64e0c38e805705fa296404b8ad50f0a2b640118acb159a218c9c1869527ce2dbc37d86f709561e742cb81f3186e1d943688483109e16441644c378e2a37722cbc0230d2a1b4c6868797186a120c81e884f019213042cb4b6f85fa015c21b886327061a549f3820716de1b4c6868797186a40f425180c900ee0c5461b918281930c5c064834696df025c56a82fd14b20b8c02b837f0e2a3cb217ec78515b2008c21b809700ae218c9c1869527ce1c7c32d81f9099a1e0c17e821b16de2a8418982a11b4e5324a714b6f80ae4f9c4319383012e10dc3c28ad90d2a1c7c26682fd040e2a2c1b4882310363b9a17ec1f91d0e1c7c00a92b90fb60bf4aba4785886e025c02b8acd10c64e0c9f3881b1152238449992df15421aec565472192661e0c8b28bff001605ec3c24663819201da26dc0ef1b1228f2266c7990ddd025e02b8097156a218c9c193e70d2a1c643c686d303e6329c3688935103a2a2c33184cd21f6136c467879d1ab22b62164ce9b1591025e02b8863270635849f3405795ae015c04b8ad50e42236402d8b6f17fa2fe49ed86950f1a1b4436982c91a4e133c37d4b6f80ae025c56a8ad71af6016c46c87211e764f6c34a878d16de0b2436982a304960be279dcad700ae025c56a88d926363cec5654f279cfe450a78fc87d20d60e6276cc5eb057213043ec90909cab538c1a14097812e2b640118acb00ae2b5c4668f3a82d3024c786409782d22ad456b809715a61e8440d8e331baa2a8451185478a8e2b2a0b4ce5515922b5c04b8ad30fd205a456c8e651599395656b805705cb236c844416995ae015c04b88d51a0a1a5438d8169129231c41724d05804636d49ed416995ae235402b914b0e4e41ac0b4887d185a0d6c9ed8f270d2a081c37d84cf1a1a405c0e28d0482d32354a04887b0e664f6a02bcad700ae2b540b48a5915a2025c56993b31515357e2f58e5496b3233446388c52a5e1cee2b2828a80af003c5658ad1012e2b4c5ac873b1eaa3b6439d8f5502d22b44a0d8a8b1e3e2964411881b27b629cc396835f00ae357a7aac73b1eaa4f6c396887a9eab2ad40b48a5915160d94568941b1046206c0378ee715413c7e39d816914b22b4404b8ad310f61c0476a8f6915b13a0e31788c28e7705a456885f10bd628f47aa8a5882d305a49ed8e830e7623646dd4e8382d24f6c67693db00de2a840078acb1036233446d8f1e96b3234c56c8acd143318d46be416982d223647b08e191516003c5658a3d1592208456692eb1c0105a635e816916b22ad47b28acd1516025c56886c3001e2b2c9758d11119a3a0c8ce8a189ecb2d6455a8a8b001e2b2c40e8f65072e16744668e8318b22b627b2c16916b2)) (q (ReplayFast.packedGroup 6 0x15c42684ad059e28d42f78a851036207453c8453116241a41ca8a6d081629c23bdc26900ae21342568a85011e1fa43ce82b92145114e04787e900ae213440d881d001e428c7448a76859f1dec02b884d095a2a1413484530c5e29e431a82cf14ed1dee2568057109a179453c445380ae21342568a851036114c53b80f527fe42fa229c057109a12b4229862114f1114e02b884d095a2a14047881b08a6236c79b84671391114e2568057109a114a134c4ad011e015c426877b146a09a45288a790bb6256423388db119a213c53b862111dd256602b884d095a29e44ac802314ee29d43bd8979946a1174536495980ae21342568a7914fe29d40478e651509213e54280f527fe29bc53887ff85c6101485d45db94ea402c31d8023150909a602b884d095a29d43bd8a350ffe29b439a89b114fe176c047882114f23994542802304d11ffe02b884d095a29d43bd8a35119a3e2c53c477b895a015c426877b14a23d844668057109a12b4542877b14a20e5c39a8a75103a063c5388a79199229b23bdc057109a12b43bd8a6c88cf3a14233477b80ae2134256877b14e91f861ca818e8ef712b402b884d103a5664542877b262629c46648a788ef708a40478057109a29f43858057109a29f404787e9103e206c851949c8eaf2ecc2c846eb8196429a361c79d091d18065818aa715223be45f344ad895a01bc04787e90e66558c7af85eb071245ec1c68601119a199436084b9291a1b0c658891b011e1fa440d881d24951b0e48d808f0fd2206c40e859103e613b492546c1929642442e585d100fe481a332c5eb0e66386c26082b90ab24242307c4c7109d18066af84ac8b2f18d49c24587894a1b5a256c597071e12b41f888db00f61ffc44f44ad895a22a4037891b011e1fa440e92030b2e0e3c25688a900de1a5438d84cd1976460c2c38d8f0c0218bc7f78bb50c0e36842324601903620747d94597895a22a4037881d0b2e180448d8c4d199d1806256806f11b64ffc39088a91fde023c3f4881b1941165e546806f154612b4208808f0fd22074901806f1546104434a871b0b2e2b8c3c184ed2ae21b44a2b91d31b05165e40d85ac895b01bc04787e9095a2ba456e8aa3119a1c844418a5b151a165c65d8c2d10fa28fc55b835b03520ffc6424597919a220c571871b27221d5a256c4ad11b62334ab18cd08b0f1a540fc865b186a225ca6844ad895a1c6c65d8c2d00e2059c96f806f09b6363c2558ccf1036208475744db9cfe1992256c06f011e1fa402b84ad0e42136c5ac8883100e15547318b8b033e0a2a26dcef311f23c9466844ad80de236c466848118490cee1fc8c34811f023c57f8057011e2124584884d1502211458e833b09b62bcc31a8631095a2c7c57288cd1c61136e3178023001e406497c44ad895a18bc03786350c622c7c57288cd17161c8444188c705aa01242aa87e10e363b62256c38907e2236c9ff8af30c6a2c7c6ca89bd0dd62cda19dc08f00ae211458e884916121ccc19d43a78712494a19dc08f00ae211458e884d15020cec52585e5095a2124584881b074d12b641088cd10f617ac54c8bc115c90e9e0378aaf163e43141c48f5f2a210cee0478057109a2a044228b1d00de2abc40d833b11b623345619061163d0cee02b884d011e2a044228b1d071e21242ce8b08811f015c4248845011e2c2c9ed88d915f21ce470c8c91067632ec522433b909221145858a9326361174576426d9712231a047c057108a21340478a8304da2364841426d80ae21144268a8319fe236470c8a6d00ae213451a8a750bb6208453c8269a0162f02111c89d201a227a056c69b03f9023e3c6808f11b21cb45b68c18811f1e3402b8845015a023c58980978d2a39d2047c057108a023c05682231632358456281fb0f1a206c19d86c104da2c8413487af176a025a19dc0ad0f1a1cbc368426980ae21141348b208447015c4228b011042207434b87210446233c38c82491f4a2c84164caf5089e13ec78d40ad811e015c42280ad1626015c422878d1ac207ec366826d16422b140f98a9b05922ed44528f7b0666129403b85952b090b2602b88451602260457a40ad80ae21143c68d61011e07ec366826d03f202b4534426980ae211458c8b0114322bd2056cb21158a208c54d820f0159023e6b0878d00ae211482a808f16da002c58988cf16424c1c3bd860082670c5418b8076812f324ca85408f8f1a1cbc36c405780ae218c9f39383026620f40478ad9012e2b543c688cf1b32002c19986d6812f015c9f38863270604cc18a831700ee20f404b81f90e6e339a04bc05727ce04cc5458269156a0da41898aa126de025c568881b29c109a602b93e710c64e0c0478ad9012e2b4454583f111a23654390889f15a630d40bc92cf1271023e02b93e702660c4c04b8ad1103a161c0478e9d15a9023e02b93e702662a2c1898aa1107a025c56888632706329c0478a5882672b3402b826915b2025c431813304922b2c31a8ad11036207419d80570266218c397938284d304cc02b886327064f9c13482db119e015c431813327061cdc02b93e710c64e0c04b8133159a09a41648ab515aa0924568881f14b22a2ca0d82e3074e2294256862d094e14c426d8341068e1b5c307839e89b71c04360913d0f3a1d6c36144ad80ae0db4099870127ce3cb49f843a78f2e) (ReplayFast.packedGroup 6 0x23c3d088ba814309a402b8845109a2a0c14483f104624e0c9cd8341070e538c0648447014103263c18697001a224c09a40a180ae21144268269150608c49c18b19005630d49f883e4805709a402b8845109a2a0c14483f11f0600b41448057108a21341348a832706023c59087a111762bd4991802b03161a54669402d84d2015c422884d15060a241f882312706023c3f484ed01921b4c36c883b107a1a5490b84a7113e04d49cd83410146028422b822f188e56842e9802c8193015c4228269270621345418231051213b41f88797186a1e6406492170daa128c03b831523064e6c9f88fff29c60f94223cc4312650f96047826900ae211458c884d15060a246ca8b210f422532174c3e50de90a2604787e904d24e0c02b8845109a2a0c2df8231051230d42238257068e0d0409a86d70db2485c06382e9073d095e61a883d0dae095c452444784d24e0c1448c350462015c422884d150640f4223883d062a0c5c3c286d6888f015c42282691536111c02b884504d22134541903d270608c41448c35094e1b5a223c26900ae2114562884d15060f9c55883ff07924e0c1188b010d2a485c58989ed14d235dc52681a906ce111a365c3f900c21e0c335800d27e2113e18a8a088513015c422808f04d24e0c4268a8304620fe4064921705120b2407787e90b7e113c3658347016a0ba436a84970b411b2e02b8845109a09a4541823107f2032418a80772706485c1448ce705d309a439b938285930e2ca684289851209a402b8845158a023c53482e3109a2a0c118806315360ba4580428984d20a2402b884515362b145348365011e0b8c9c1884d150608c41fc80c9242e1fa42df8af5160227ac4d380cb1b4e0d1c558831507fe01dc89883cd0592128c573800d206e1d3458c428984d2015c422884d1506023c3f493830b7e0a2457a45bf8046238496f428984d2015c4228ac5011e29a41719383109a2a0c11883f90192485c0318a9b160217d41448ae705920ba6526839f230a2ac41ff90ba85930fe403185ed01960d1c41f940d291a12e42518495001a4a92144c26900ae21149c1884d150608c41fc80c9242e2b140478b011042175c3188bc1149a032c1a3831500ee128c36b86d50eca1c046ee423184d2015c4228b0113d6269c515884d15064e0c04787e9104207540fc81fb14d2213c55882c900462bd422782e915ce2ca431882890d2a2a6c2df8ac517821c740ab815906ca0ffc1719037128615ac2b68dbf11e62d9c021820d046116fe34a81f907e223448aa8d95113e4a0c6938c350d9610bc0ba8b7f08e10ba62df828980ae2114134884d15064e0c0fc8a69011e2c4c3858289103e0ba22dfc2692706015c422884d150607cc2c881f92b0a0c5c03b92ab0e3a4772144c05704d221143ce9383011e16fc58c879f16260a244268a8303f2349c8e3428984d2015c4228a9b00ae21141349383011e1e742df8b190f3e2c4c03e80810d2a0a2438e83bc8513015c4228269109a2a0c9c181f914d2023c3ce85bf16321e7c58982c922aa2b141b287e903f60c040f9884f05122ac4411881b05ae081c77345bf84d20b240118057108a213c558884d15064e0c0fc8a6903f6023c3c186970e42515c3ae88d10b7e2b141718a9b1b020f24335853123a2359ca4a42c9909e09a49c18057108a21345418b01011e208440e8b2112b21e943d08b1316321a543c182c892b309a402b884516022c84427884d15064e0c410881d12b22c643c1869705934f64164945692b309a402b88451642213c4a6cab110362a6c48ec4111da122ee1348057108a2c0440d85f5164d213e1348057108a4e0c427878316322134541831303f229a4047881f117656145898a9b0f3e23be385913c917709a402b8845109a2a0c9c181fb03e6213c3c183e721e21e5c48e844f15ea04bc5808821103a164464e8ae6909f015c422884d04d22a0c9c1893303f207cc0fd808f0fd2207c6498bb511de256447089c902de019c29d85310da21c0459b88bb109e02c477f8fdd1195213e1348057108a207c4268a83270607e40fd89330626023c47789590fd2238453489c9192605bc03385310a761b443808b37163256144278b12917b1e7c89e48bb86260f9c45d88bd23ce253259bca690eb61e743e782e916252726134808f0fd2015c422884d15064e0c499895911c2207c47781fb19262ed457a861f06260f9c0f98b011042207462386bf117a21043ad859109f62b9c31885f892b3015c422826927062134541893303f6324c5da8af51602206c40e88d1164218d44ac8c99188d25661348057108a2c044268a8319262ed457a86350c3e208440e812f0bf523be0fc8a690d2a1a5c3638b13059e2c64427c79f05d344f454d42cf8e021c2c36c81f914d109a6134805710920b3c55e93db00de2aa440d8af905d2003c576884f0d762c32427cb0500de2aa44668ced291d0ba602b884904d24f6c4278b0d00462334174484f80ae09a442493db26fa023c3f4877b948a1c9c57c8a93227e2b7c2f584c118aa012436046b9973e2282174c82126fa3a9484485d50d720ba2256c3f91d410b3e02b884904d24f6c04787e908a634141678b0c88a7236c1f88fd1166e406c3c58f52859f09a402b884927b6236c0478b0718ca17ac57c8e65192109a616788cd1abe09a2167c77b04d2))) (q (q (ReplayFast.packedGroup 6 0x2ad23eec3bb247223347ac8abb0a162c0c5488c591606207c57d885700b6003c7ac8e04836b016c007806f119a213c0da8ab914821f743178eeb117703544b847dd95ee12247b68aee836b003c31084590fba28ec31a81b4909f29dc3108c168fbb233472745219a22233424044e5909e2bf213dc05b103e003c7ac873519c201dc18c81ed03a6497c27686d50da6259c13d8d111e4617ac0ab84a7112e096c4668b350a42134c27287dd09124d0c426801124d6159a427ca4915e2116453f484d827e3df41e0819b0ba1211610d8bf690432334735481f8d2a13045a6856f0b2204d2162c2c5154920768438ab290374af4a654819862e4aac17444ff89fe48d23c2cac710b22ada3a6c9951d7a1cb60cf855505151b2e44f8ef704451b2652e857d14b1016e39c805a8c932a342c18a8e8b7b2ba42c18af68b6f0c141af91108a9338b424e81e3145225ac19480bb1e290e761ce8ace8a4f3c24480444793022a9a196caed14ba29dc520832d15950e765398ab5088e296210bc91b073a085c29385490afa2bac55c90851549152655a8acd15420f2c5ed452794ee15f45394217842e29dc53c850394de115631a89f4842f085c22a8aba842f216c6e285030796085c1ee4503954e16f455241158c4237d2069c07f00fa1f9a02dc11511b2016c926887d01a631f445083f510f617c41cc4455956a116455c444792fa2a82162ca6f1542116451c40b3816601da017c02f0c36185c2ae851d0d3e365a08ac0d318fa236402d88a107ea45ac08a891b10fa0d6cab3887b249a37141e485eb09024b6c1ce909d058a40c44fa863b147d085e36582170d0a2b0452490d315a50e7654491a3150d045646c805b249a45ac0698c7d11420fd43be8114863b29d453c900b04972f0451a411591523b545c7802311b21554125844707061f1498292e902290b1654385271541095e1ce8a9e822b371422f83dc80b7034c3ca88d904ae200c02d8ed5118a230c1c1887d08aa0b1c14582f90776155202dc25701a61e545da90ab00b60eec17b95670a91016e12580d30efa1e545da90ab04ae31f40b78dcf11b2016c18e81151e0a4c1447182c515ee2c6c239c88d07b90b1698288e309120f7208ac3031b8a2e0c1e0845510f9016e12580d30efa1e545da90ab11c6095c4018c7d02f205bc30f88d90a06016c23981670d920be416293310dfa20ec41e869f192a12ac059811501aa107c2db86488d933fbc4718455072a3c2444d86490d9229b45489079143a2a2a364cdc500562f0436446cba0ca29ea364ca39148a37dc524464994ea2b2493a8adc839b1bf437a81cd044115c62be83dc89c32c0c7278ad884af034c3ca8bb511b221ec12b956707762ff427085eb0a93238c7f78f091bde350a270c0d30efa1e545da824b04ae0eec22f831d11b2371401588a91daa33ec5c7844707061f1498292e910710e0e462819f1185095e18e88d910fa034c12b8ed519f656241c1844780220a2c3e68b52870731f40ba8dcf0732109423841cf82de3f4c1e081cf0509095e0698383063a4d6c3be824b11b221ec43e879518fa05d45da8dcf0c3e1e4c2f585f111c63fbc82e839904ae122423894ef1c420ff40088573102e1e7445c441f883e2c0c42c8adc883f40bc9fd885926390e0e18e88d910fa21ec0698c7d02ea1e545da877d1b9e187c835839908e217ac1c1881709aa3f2c37e86a1258d0e0e1fe879d0f8a38747f78f09083e117c45c905c863b236443d85d510fa0d6c0698795176a092c3be8dcf0c3e31f43c98bf900de3b9465d838311523b542aa8b8f063a147c41e883f062a0c5c03b84471862555a22fd257155a22445784447a5d20c0c015875520ae51749648eaf092e12ac2b8438388e64dc498285eb07050f965b18ad887bb00ac41c4383a6b600ac471831d060620e218ed3f11322071c6e342db952e2b0457e898115e1095e982802b26e2381a069c0d311b2227444f817b10fa21ec12b8067207a2f7491d82a5103220445d2879d0bd617c426a8223004600bc32487c90df60b6c18e88410c0e15bc1cc431d83960c7216dc02326e2005c2ca93bb0442246c784862f11721202069c8d9113a227c0bd883b10f6095c033903d17ba48ec152881910222e9406984d50446008c01786491c3a1f24a4f85492775095e46c887d02f60194a05853708be43ec1dd8ee507f5092e46c872d0f1a095c43e889d113e05ec152845f00ce14ec29b8e09049643ea144c963113909a66028ac884af1e3439688d9103221ec44e889f281605ec03384e105523822118c2d3058a204209ac5eb0e4e13045b8856517d5028e46a83828143231c2128010811f1cbc8f940579ac20fbc63e402d8a7e373c1ee402b805a09a402b8845109a2a0c14483f104624e0c047802b0f2e028400686d7163220f434a869b242e0b6c1a38b130492028c468879f15ea0a8445d8b20814309a49c1802b0f2e018c0168057108a2134541828907e208c4a4c8257026900ae1348057108a2134541828907e208c49c180a1107a00ac33588930d9618b2015c057108a09a44268a8301420c4c18b8315107e20f458c802b07c9062e3d0891c805700b4134938300561b243cc8c3500ae21144268a8305120fc404787e9112a2ed40ba817915ea4fb40c58b21088e2dfca67444780ee3f1ca9888c28317) (ReplayFast.packedGroup 6 0x5b402d80a9123600bc240838d1e463c2406681d282832a8451c8aa7150e44fc55140cd8b5a50ea017c05b001e03340b68141005e02a401180191cb616547488017040621cc43b8f5b29c6185c31784891ae63c247644203804603d448d805b001e1c9c6b9888106b6412c0e9825704062834574420389123fb43bd84e5189a25720e9c1d3158502a60b680cd0b2a02a430a862f00b6008c07a891b04062074581420389120ed2054c16d004603d406685950032080c28e855d0ab6185c05485d300b6008c07a84891236393483a87dd0c760ed2101c5332a9500be0b680cd0b2a003c01180f50d2a3a4442080af0c36185c01785f700c63ab20a0c16d019a006400781410e361a5496f8b7b10fa052c12d83988283227445082ad019a1654780816d00b6003c01180f512222e043cd8071082a14f429c90890281074e58f8aaf15ca292c5e58a9882db03342ca800f00464f3446d8c3311423c040248bdd17a614f429c84151c3630cc0a0cd870cd10336007872700b6003c19c821f004603d406693ff279a3c0c20988410b2601dc46d88a11e5e0fcc6198c8b1b9a00ac6878f09050e074c1038901040503360078339043e008c07a80cd0e36050461a841329ba22943698841078e3bda0a0c00f019a1c6c19c821f004603d4015825b0546006c0a08c4b085e185430c8207039636c42c6816b02da3c2448d8347120223cc48c8a868283016c007821f019a0ce412d804900c615dc70d8023043e033400782a30e360ce412d80f50056132c30a9301107e05040088d0f03e63c2448d89012b05132e10f802301ea1224317828b082a15e4784891b1166350a151c71b067201dc30384150c2a21c462584c70515096e02d800f0e36008c40f825b0c0e105430a8c4b0515096e38d81ed0b32086c2b79251239e134c3f1933104b5033602d800f0672087c01180f5019a0a8c78188a502da186430d858d0b263eb403b94cb1e12132ca2f42a3804603d402d80cd001e0ce410f84131e5e0a8c784945e86731a7c35080768547016c0078729004603d42098f2f10821354303859904361f8c8e740cd843e016c007802301ea1504066841306720a8c286454180c63c0c7bd4339843e003c01180f508260ce4286c0770b26503a19cc21f004603d420980cd0092003c5e8924700ce0ce445088a5068614f429c89448673033410f800f004603d42098bd1248e019c39383388a13081c48c433980b6003c01180f508261a8479783391236095466884d50a1201fc6258dd08a133c24244829b0fc6133c37b8c4d1102081c1ad850889ab008c03e8fad1ba10ce6007802301ea104c3508f2f09aa225c43e8f0912360d6c19c8d0f24aa074c1038509004603d448d848904aa313466844d580b6003c01180f508261a8479780490a82246c12a8cd109aa22041ad83391a1e49540e982071e1212246268509951a316c55144e595c6292489f8a9689ab135460a829a843f016c007802301ea236445293cd16be1394031850d1dee033403b8e5b043e0a8e1c68b4e843f016c011800f16be1394284850d00ee1a8446c88a501ea4f3477b8e5b1e5e2f44309860d00c61224784842d249e00448d7821f05461b0c66848d980b6003c01185330e4e13962729423192a052a285c4c71f4113962af87e3283201f4a9993b6891312240118a2326e1122622f848900b601bc4668b1709ca2364410850b15e229dc55c8adb166a0a0c5478a41166e2b2a285c45f00de223453f8b631492142c22c8ad296c71224466906b09c90a0e1cb82828927231c637849316a710a40084b37919a3ef259aca5d00de29dc59a90d115d92cd658b88cd00de282638d8f1e89cb122422f806f119a2c5c27289c9931a56641cc8d2a89cb27242448b0f00b6117c54b8b17158201bc53f88d9160e2c9c53289c90912117c4668ad315e201bc5048ae322761392593c2e3041e1c2c1ae8df89393117c244888d00b62334547806f14ee2bbc46c89c91a223d8456d8b592596290258bc8cd1a8a3d2c210853f143d2826446845f0912233428586311ec207424c6c1b5131a48e24e4c88d27662972244c4891636223457b499190be016c5618a8114ce2c5c7da8305041e32a43458b1f17921b844668e3892e33bc453f496194e20c144b0422585a208924b3c01112c703b42e849619de22b024acc85f2941253642f86db14e22a148518c109287102c222491d8502065a479c8f314764fdc51a48f391e60ddc1b98a5691e729c41be8a5091b32bcc4468b16860319748db42d79522258457e42a385ae074c151830084fb164413e8eb889af1f543eb80108997086c8e7427b9222135c365424f89962b620dac735204e06d40e4c58f003600642f584b90b96173c0ce8b6a836b06d440f8f590e6a14844548d111e4608f4127842d05a2478418c869b0392332c0cb424f836a3c8c11e8d110e6a093c34d81c9039609ec6b886d2849f06d479182470e6a409c02d85eb0d8212f440f800f044e01dc127807d05964b4c33380951dd5213e310867a8fbb371484e427b903e3d6439a81ed09da09ea0dac1b5049d12868b7955314e1093e40f805b001e3d6439a90271e4617ac13d86970f0613b4368824f28ae129c8e886c084f7016c2909343001e12820dac81f001e3d6439a9027077609ec34d8697247223343ee81b5176e)) (q (ReplayFast.packedGroup 6 0x207c35e8140858b29bc54f8023156629541718943150d02f6550800f154a2d3c0078aa5154e106454f8447147206a455085e50cf218c4551867f0ad202f4399857d00560b142cf84971a511066223800f154e10641c482c48833106405e8733001e2a9455584511ebe2acc01c8aa2888f02f407d80bd153e2a9c223956314dd111e20c87e9126d106602d8aae84f737845374163954e036c559802308ba2a9208ac45d1545036e6608cc8817b2a1c08a8a39001e02f45598ff315422a945548aa70c4218d42f28aab10ae15f4341897f1406270c20c8647057e036c4854115801e02f45598aa5062e2a7c2238a86817b003c555805b119a2abc05e811502c633b413d4163953e2ab43cf8aa90ece058a08acaa700b636d418b82c4817b2a9c05e8a6f0ef61b945518115062e28e208acaa1001e0454552477b94de003c553805b153e24dc16240bd9542003c5528aab155215f4553862100b62abc38188cd005625fc50189c308a633b48878a9f14aa28e42f290110b46167c05e80b9093626944d0877b0ee6082c8924b4f8c422a9a49bcaaf155610dc0078aa5126e19a45594937863e10dc46686cb0eca56645548f6114aa1c2c70746699fe618d442b866888bf2d3c22f449f8bd63154024872709821b02061c49f126e030a5b1c713265d2d6638994ac969f008c9b84b358e1e52b2185c30b01760ca250fca930e1e2a62506c69f0d4250a24f8c19d25311da643087689347217c714499190be352a06dc84901b5087e42d821e92bb212c6a0495b91524f524a2c5df0cf9250e1ae89428fe31a0c3f8492980b62d621d5d343075524669a18bd4859f1c24167491180b6201a479c01b186123663888b7c883f1f3c20f48b790b22ea2442c58f1709059e0b38b2890ef05249784875909230f240ec245275920663de8db28fc7287c40644d990b21362340c7030d011ee64239268829f1f3c69e4143a3ae00ba03bc14300ed05260a48076818b031403b40c7818e01da068c14f00ed02be0578076814b029403b40b1816201da053c0a700ed006600c80d082a700640a94017802e054a078c01701e11dee1be91368eeb12f42f685d08e9b00ac435465f95a200ac5ad8ad484fb17442e7865f0cba09f2361cb5b27261c3453346b58c421ee2334c8af28f64e72309c0f51495183662f8aee8c0f06440be41839712060c00e45998056167a2cac8d51cda230c46387d5084a00722c9cf991476295c1b58a888adf1914546840b156d152631a8aee8a1b297c31a8a5c882711d4209846e89eb24a457944e59816295203ad16300e905160a2807689ab1c5453544d3863632c21bac37524c90c6e18c831a8997128ca25407580221f4403a40f3815603cc45244a18c6a09ba241c89f085f14fc237846d02ea0a9c03343c78b5618c41e392f8883f1a744f886b4882f0fc4126889e882b365429f889e88270b1c9414029891200a423343c780462bca07ac0f5062f0e542f88c12821b01f40cb40f583a603d418b8ae5078e2a047188cc5116e23345578b1f15fe222c209862f0c6a043457943c7878e2bfc4668b1f01ea003c57986351112074c209d3d5163d0f1e18b8ae50366299c561831f0be203d4588887b21062a643808b0913220c141e38e2d03c6212c1b8874315aa12744b58a2713461dd45f143c7909628a218bcac301ea2c4407c8a2713ce268c18b8a8100562b541e38f6110ea407454c8305041e104c58f95990a922c22209ce5915010f1e07a800f15e616ac0e988cd163e4be444493d4862f16ac56181d3116e2abc18b88cd25622c7a18bc0f5116e074caca40f581ea0c5a19cc3f91f350c5e9be8a8081eb4c4c18f831706722c2407a8b1f15e62b0c57f8981153103d60158317163e074c07a953b28e50ef63ce8d54876b078c4258e3e8673212c18f8317163e074c35e8aff28e62a6407a841685470e541514317919a41aa176c69d0f9e265475e874d0706109c40a828b0aba2f62151c5f10e4e2212143c8cd10f5095e3939001015203ae0759284843f1c9c74f8c6c8407067c1de41d383a62c7c10182ed0e8e2c748448b1110be2a62101c747119a2c720e9c85b1531072626084f4836f3c8c18f83970726292c56a920b14461164579416d95f6395c581414b894228dc5368373151104d65488d13151902a609a8c6c805f00bc5da816d029607241fb80a903ea0e349858349062e4a22054c14b00b6003c0e4802301ea080c054816d063e246c78481d31b7212240664151907a0c5440c414b82da00bc314862b176a016c007802301ea1c6c34a87990da2539c0db8607009221040a58665043d052e30380230296120c0a8829a8297181c0a58077015e187210fcfad299641c20e4c21f0392008c24041c9843e080c017816d0046016c07a920b0c52122448d81c904ad096e57e8a49210a29fa12bce4d10b203320e4c00f0e5216340e48b71098217ac68a86532791087e017816d0046016c07a861f28be20a4054841e840705b40178629176a016c007802301ea4ffc9e688db17ba0a9c61982030712371412b908900563c2410f4257a8fe2b5210fccbf12025294a38420388ea11b40c88f62836f1a540db402f805e05b602d800f004603d4015848926264df435e891b01523c249ca80cd28e502a602d800f0e4e16345b88d7312b500be244802301ea) (q (ReplayFast.packedGroup 6 0xbc244825b151e1674835885b072a0b6e405860c84b7033c0bf84890c6a17c46009343115d033e56c825b005e120447c8b1f1636033c586869509020b6c51085f11e660f9415c86650982044c14d85650ba10f9634a8ae91e124c0c7f793951e4e3f0417440cf890229ac06782db863e01ec9be8db884b72d7c58d802b09120f9454e8727162a37b49eb806f017905fe16d825b036e24443ce817f15d22b740118adb17160a1c466906b0c5e0e0c2ea8a8d147e0a2c5c78ac90102312c91186210d4208846dd8bce8953291422e8a9283a7020403e828b1cd105fe01782db036e2e3c3ce891104b60b6c2e081d317163e5c466819f10fa0a2c04085611896488c10285570d4208848a582470aaa13cc0bf90ff0951074e2e082db04b6074c0db8b1b1df23fbc2408efd14d61a143b3871112ba2a149be887b949e177caae45c185b6096c0e981b712221e7434a8b4d238e12fc25d87a115b21204779887b063e3c249ca85c11e4e0c6c25388410162088491d911890f736e4ab18a848f432e2c1018f968b831b540e0901688a315845c542db84b606dc488879d0a422e1212dc1d3036e24443ce8b9f119a2e2c7cb887d07fa0b6c3cf84510b822d745c480bd08462f6c5ea838d04b517060e982db0f3e2b8c0e982db0f3e11440db8b9f00461e745c5862f03a22dda228c1b703a62e7c48888cd21d50b6e0db81d3173e2444466887b0be206dc0e98b9f122223343ce8f9707fa21f45bb8a4705b62f6c228838d1795114652381b703a62e7c0118aef0f3a23345bb845116ba2a5422e8ae088a306dc0e98b9f0f3a2444466887d05b63e5c1fe92ac85b70d6c7cb83fd171601ec051842307262a546e28b892132298a0e9c911036e2c7c3ce81d285a30e2422841d3919a2e2c7cb838310f621f41ad81d300f601bc1c68ac3017a10ac2aa8a9914ce0b4414585c10dfa2c4442f893683a72bfc0118af301ea074c56a86211fcd074e7cb83fd1716233407a8b5d1712108c99441b785b6184c0e9802f12fa2a643d081b715ca03744ba41b785b600bc4be88a903a6244477c8635174206dc850807b00de431405e4ba1968e24443ce8b859ae631b23d0c2db0c2622a477c85e521250b6e5c2802f0f420b6a5c2c02f12fa22a4488818f00f60e548508ba12126116477c497d95e61e84578491192221c9c5a349739e061ae2488c79d170a23345c58f9707061c9c4b9828b12222c44587897d1c4601bc7d5873f1e2e2eca4bec72712e624445708a9515f600bc577845d062e291a488c9730e4e2e14017897d17b624447d58bc9176d2446466802f1222220c6da4bc9970a1c9c4be8bdb0f3e2a5c4b98ae30f3a3e5c1fe8d63062e29224becb850f3a23341c18b8b12e60a2c3938f9707fa00bc21b8e2300de3eac5db879f152e0c141ae8edd0e7e29924b9c7270f3a2e147cb8b8b119a2d745c480bd08462f6c4be81b517922f544b94bc98e4e25f40da8b850f3a3e5c5c58b8908462f6c4668b5d017a0ff45888afb14c63fdc7d58e31176344a4523497d8e4e2e143ce8f9717162e242118bdb119a2d7405e8bb117a203d489d8e311f562f244be4bdb95862b043cf8abe97a31c9c5c2879d1f2e2e2c5c48423119a2d7405e83fd0e7e2f449f28bd58f3e29944f68a9697a32c4457d8a47179744a45314bc98f3e526a5dbc61315e62bfc572845d153125e64bc8a7697671c9c3998bb1960a2c1c3cf8b08973f3b1c58a4b85963e3b1c3938b14970715743b14b7d8f7a1d725bdc6310c76300a5b7c84710c603bca5549c5a00217b407689c50b952db6ac2871916d7274418d4b5d918623142138b8896a7216c4804b4f91122536454894c923b24742c8494d94fa2534536497d92fa298a556ca9721a22a624d0caf321a22bc24bfc3151d51119e3908466926f083c7744785915229c43c281d6903f38cc05e481396a6231a207c40f1ee9060e46990e90602060a3f3c48918211f8642c8f728f63195c32980108ef720445d287e68c9b0e5422846478992173a075c4c90b9e172c07680eb10e1132641d8b5d0b2100ee26384c90075106670e8812830f19340c343bd86da2622162c7230ae6203a13dc7c50e32415446b82318f6208c4693426d8e3e09220a0cd9f04d902f654380bd0e4e050413d8647185909ee55083bd1472106455182c504f5191e1de841927de2a8c0a08aa111aa2acc0418aa6883305041de805b017a085e2f584c10d8201241c983d082c73d7c33283930091050654f83bd147205040b18aa2828305041de8a39153e0d9c02d80bd0bd6422426088cd0d822acc8bd8049048e207c5fb869d08be00bc10b4141877a220443e88cd156617ac0a043bd817a0ef49be8a6e877b1f841de80bd0bde3cd443d88cd1566246c12b8d730b1a3fcc10f43bd8be22a8405e8f0715462a7c553831f01f2220443d8397119a2acc31d912313022a940178419077a2caa20cc97f15462a8416288cd15662a9c02d8aaf14aa0b8c1ae831f14062aa49c68711128652041ea9452858b2a8430f8aa70c422a940a18a9f017a00bc34e805b00462acc557802b058a2aa40548aa30c7610649be86bd14de4e3452a82e30e222a1c4a18c59079220b4223d1ab114910660118ab3017a00bc34e814101531c9c2c680a8858b02f43938143005e016c0118ab3155e19acab883c9058a) (ReplayFast.packedGroup 6 0xb4c6934087944e1c7434a87150116021c37d82070469207611484c1103a289c33b88b9145519de5058a0f0112023406688a91a3e285c31086310bae19da45cc37f03aa1c54464903a903b207402d8a2a903b1a542608a0f09561c74505881d169627ea40ec78d0bb21d1c8fa8de71b32284c5d48a2e86ff0dfc4fd881d14560a6e14d8a2711030de4026806d009e01ac02580690fda46b40f1871320750a6e423829a8be3289c03d85f086ff0dfc515881d80f617c43a9c05b144d17c6026806d009e01ac025806911fa1fa40bf808b011a1fdc86787650ece1c0484b8a1a86ff0dfca09874c8a5b210c5b1437f86b60dfc1a083f1140d133634a8156889f032c26681568647285c45c932e85370de4605407b903a01ec50d89b10536281c46d88dd1456289c38a8a17295a282a14dc07b14361a7440e87830da213b4114843705f228ac1bf829b099a113c191850507ce324c29d8a0b0c5a007c0bc8a0f0a265612282c4ed019e0c8e19193d8853708a440e807b14360be44d8869d0f0613b414d89e500461d743de88e085f326c402d88cd019901ee40e852d145601ec50382f906b60df444085f113e50be640e852d145601ec50382f9144e1c4404580890ea601bc5018a170892141420283c91a3e022c046890d01120234452889f0c3e2334042880f8c6a19ea3a9c2f9144e1c443548229219901ee0c7814300f60e545058a17142627ec22c89f28a5b0be45138711108623249c942f9903a08a402d8a2b10861c4c17c88dd140e0dfc9c942f98d3a1ef43be875d0eb620444078753058614b417c885597ba374a40ec855103a23261b689fe9173178c505481d903a21563938a2a903b0134027806900d601b4025871d184246b2404c69d098e1bfc2e589f10b9d1bbe34b86ee89031a748ab4085890202123f5d46f0ba51f0e4f589a716d111c6398918e8407312c10142fb88e20bec201808100fa232235ac69d16f91996392918e8bef0c6c1e245bf848a20742fb861a8a9b15ac31986748a2720fc751859089ab199418f8ac711c22c8458f8b030b7e1534586802b15b2178c35a903d101218b40bc8ec1162a1a5428987c317ae196c26a45138a2649e23e1c6cf0946215235acb0d0f2e129c5c68ec11629153656c8b21163e1c3ca568b028a9718dc35a44b38966152c2a685f88b7f19945908b1f160616fc3c2cb0d166a2b62332cb21160632bc56c92651641198e39b89b08cb346c444e45c1920623fc49788f50cb20f622b7c5110f1218a4a24452794ba29dc69c8aa48a1b006c35285c0836f06dc45744f59446123a229c0cd00f61c9c00783af87e2236c229825b895a1ae2127caf30c6a2bfa104c733053506de458856f101503363998085019a08240db829b09120ebc5f9824f129a096c531850d1afa299212dc0f50912096c27a424f9ebe1ccc12744f5956a29cc545840b0b6e2b4434a821e875f08247f780850e66033414d8489036e531a14dc69709da1e0c4f286d10f861d820dbc29b04121ccc04288db113626c40148d5f07fa06dc1bbcfef1e1222e214dc209019a1ccc0158085017a033c14d837712024d0c0b18f0886ef00ac06680bd0e660824067829b00920214480885710b20ddc332946c86ef00aca96878485370214480873326863c24857824f8d2a0a6a104c0cd0056003c51186950152149c05e40cd8e6601bc0669571005d03360378733019e033434a807b010a06dc05e888b0411033639984cd1e3a0fe4066806f0daa128c099834107120d1c3318085019e06dc05e888b2ac6012426d866504134d6c24740cd8e66082403d873300de033cab18049049e021406680bc849f17ac25c86c0841301bc39984cd019e07cc78e83f90266198c1d781f3010a01bc05e8f57019b246c44584f51e120332067c69709da1e0ca2b86d11b06129c251808104561702042cb03010a1ccc02d80cf0d2e2b6410486d10da6129c4d888db06ee558c03793d90092293ca2b824f1cf247442f586c086ef29ac02d8b1f010a1ccc06789b111b62b1c171869704121b4c36884a3094e2a14794837710fa02f2104c08500b61e0c067408594d60214542820906ef0dc41bb8ac7062e293a104ca6b161a0214542820900b62c7c58a86830e0e078c54e820f12ba08cc3f5913c8413016c10444e186362102104c0cf0d3a2c7c0428a8514d6138456383710e4e2c340f1820909821bec43dc2071d25082656c84e1163e02145428a6b158e0dc458681e310962c0c51789ab13de2ba49818a9d1e120c149ca8a231fde093c891864b1dea3a4c51482092249138618b8085150a050c2704085810a24441d3887a92234df402d849e90f702149be887b1446331a47cd349026502160428ac714d62a741b28b15041e4d6c0378ee9017921ee5748b031fde16f443d4085810a17ac21a4085810a44cc22980ce810b29ac58a8a4f153a0dac1078ae901ba2c0c2ef8b15171e003c8838fef010921f648d93f88b831d743b0855f0a35167638587f887571e740db8cdf0de9096e01780cf02fe122412d88db07562a3c40585068757096c46d859d019e170431a83aa8b8317c439980cf0c6a05fc244869520d20a6c78488ae853713046d4829b0226312c3ba459d819e05fc2448abb15220f96205850684b700ac017848904b62bac2be906b05af0b5c57d425b819e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17661b689be8b77279c38489bf27262d941b189c70ab302ac4dd44639cde367c462445187b60c4c8af94b117110d6622889bf08c626cc1b7835888c726fc1ac836306d20db44dd89c7015626da1acc463006a3aac4ed89bf0e8e00cc1ac9005081626ec1d989c6890717a44eb437593ae0dd424143b3870a021c39881f90b750dd62ac837513760ecc4f587010e121c3438289e7136e276c0fc8385010e16ee1f6878f1f09114622889e68ab3271c1d989eb0ab216e61b489be8ab3272c1d989eb09eb49944eb4375876627ac1ba8363137d120e1d989eb295a272a228c74708a10dd61ba89c7076627ac423848311ba279a1bac37513ad120e1d98b5b13d50dd61ba89ca88c732344db437587660dd44f543b3806a118c4ed88cd13de0ecc78789e68767120c46688df138e27bc42b8033076626fa241c8cd13de215c23189db07a2273c01a8037137631dc38388b5136d118e23188cd13dd118e42b8463136e00d401b805b13ce1e94abe446387a206d44e7400b83f2002c36c43d187a2274c2c1885d006600dc2dd863113ad0f4642e8033006e008c4f783d113d6275c2ee85b880bb176402e4451806a00dc38494a287a31b6c00743bf8e3a1a542608c6d0df613bc68681c10ab216445f5437f92e229f216bc2d714f10c8e22f8b1316324f5c55842019592188456e414988520efc13c83c1027e019c7a181490d4608047be8851135e1d6c44f87bf119a0c8c1bf853b0056210413785912a4d0dfe09f8fb086d7176c53c432388520f041df82011e860524351813f135e1d6c7be889f11a223343df879d04f221440118af5158a22945808b13163a26bc03386a308ee14ec56b88410b222b9c9958b2904de2a6c02586310afa269c1918b0b0b6212c48ca8bc30b690c8e0ab86d70e6e075453483651c7909be38086d1166508061408279029204fc287806683171df402d88dd17da2a0c0c5889e836f04bc137418b97ba23743be805b0aea06dc585818b14d21cf48a041b78d2e47520c5c1e300b60f845588307079200aca878324811b1cf48c7408b95e6016c57a408988c6097c130821b243501ae27a81b6809f1a743e786f508a21e82022c3e515750086025802121620112025c06b13e6013c515804b0d7a27da035c06b141e02240468323142d01ae035804f1456012c4fb8201071a0e5c4fd89f3001e284c0c58a1680d7012c4fb804f1456022c1e885d5142e02240468201141e01ac33e4201809627dc0278f231455022e1b5804b13ee013c515808b01120d6c1c98a07040227fa1b5c04b13ee013c5158729145e347c50b88cd050636ec4f9818b13f50c8e035894485fb164414dc4c1138908d68a08da517ba227a100c40b089101ee17b807a810f1cdc0fc8341107a339c099407b872246f2016c02d113d01b603b8066809f285c0279265141501ae318863b1a3d013e0278a0706d227fa034c8871165013e02789fb06c627fa027c04f13e60dbc4ff404f809602ac4fb404d80564e4a025c087145623245058a17010e28ac2f1802b00d201ac026806d0096013c03d843f1725062e01590451415021e0c58a2f1a3e285c044808d010e1e7411a8b8a810f01a4035804d00da012c027807b1726016c0438a26831701a4035804d00da012c027807b1726016c513870b21ad058e31a9440810f1c2c867407b82c628ac02d807b02c628ac0c589fb010e20f4026806d009e01ac025806911fa08a4044808d144e43441008a1b038a1c6c80b81fd0d9e0194030802f29ba0a6c509861f145e203c50b429b919a0a22100c1630be228aa0b1c163031627ec11488470402289c38a935c8403062c4fd829b031608a404381c503fa0aa41008719107a405c36789fb108e1d1c6cc8a2f142e24044278a0316d6283a100c18b13f6021c114820082c7062c4fd80870452058c51582fd144e0c8c100c881038a0802191c2fd144e062c4fd81631456211c3a38087107a08a438c8323038a405c36784a30636280c13d81d7145d0c8e0c5829b13f50bf60c589fb02c628ac42383231815058e043883d009a01b4027806b009601a403d88fd02c6016c513817f11b6022c046836a82c7016c1149313144e1c4450d81630ced062e0c582fd26fa28aa1b5c36b0fe90bf604389ff0626280c191808b01120bf43e48a0685fb062c1c3837f010e27fc1898a03009a01b4027806b009601a403d88fd04520fc417e83fd082228bc6ca88d109050bf63a3808b011a0fc417e889f0eca015c3fd8a2685fb234446e8a2f0b5a289a0c5c08713fe0c4c501804d00da013c035804b00d201ec47e82fd0ea628ac3a3881d140e234446e8a2f0316289a40ec0870626280c4ff8323011602243e4c3ff08911d4e01788db119a284c5038a2f142e216c35d42fd8ea628ac1bf832305f90dfe043822906fd1d4e3a98087107a0134036804f00d6012c034807b11fa08a4045808d0fd205fc1b587f506ff1c0447c436b8eca1d9c50d871b12c90c8e4ff832306d627ca191c8c914560d6c7994087810e0dfc515804d009e01a4035806d009646b4389884306450dfe026804f00d201ac036804b010e46b41bf81d50f9240ec38887528f930d6c79989f306d627fa043c81d04520dfc04386950e3a1bec7e587c91a4d213e31d93aa846b282c317884e810f1c7434a81d50452021c5158b4d0df6) (ReplayFast.packedGroup 6 0xb8c1ec892f0a722c0429188b911930c640f894bf078922e618f822903aa2a6c18282bb00462c8456b8de32212293417e8ae68b3b2a6c182831f04520aec4d383251bc60ca40b28a4d07b224bc29c856d22122b9c17e8b130f4a167245ac31f04520aec1e483e1158a4c1c6f8488196022b9ca35863100462bd215dcff914d20aec54d485d83e6438222ecacd08ba28f239ac0851fde256a233d0150e6a119a427c5d90995207602d8b088f87156426545c1969e29da025c04b0f8513fe02585c08063012c01884fe879f012c1e7445b8096116a407c04b13211eee02580310f750016018804b00091fd6018804b22491da6018804b0ed1058601881608f93012c4d14009806200220efc04b03bd1ec6018804b17c91e6e025803118e51e3e018804b18b9193e02580310c9d1dd6018804b1f1d1d5e02592268ea700c402589a48ddb00c402589ac8dc7012c69646cd8062422a361c031208519de025904e8c7300c47f145f18062239a2f3c03111d5176601888e48b7b00c40258b668b7700c4025890a8ab3012c01889068a7b012c47645398096240a029c04b00a5143602588fe89eb012c47444cb809623ea241c04b178511ae0258baa88c72aec5bd8ab6882727d405e440392da14c428643598b7a5574574435787ce43d435c42e7a8b62ac2153c7571d2d096e01183f111a2096a03ac72b0d3a01d211dc16f0a81045e34f86a12365042e1c28086821327e45c440a98266104a02ec8d70602017202bc5ed1ad213044e885cf0d42201201bc463005617b401b80ab070e218c1f8810b0b1a2ee405481b10476045c084900104920a9ca06834100ae565a153c5ed129612e47ce80c684772ee42c683f1069233dc02b8f9d026650346978999172a08ba054cbb908c617b4055838710c608ec67b940d045e02a431583d084772ee4231858d07e217b4055838710c6032c054940d0682015c11d88a507a218541558b8084770fc41c385ed281a0d042c68bb503de3cfc06340a997720fc41c3822f0f620f444d780a9176a180c17391a908d5042e1f880ab06ae02ac23183f10bda00dc1c3810b036208ec41f831502660d6425c8c350b9e266408483488477042c1f884630bda02ac1c3886319ee0d0408b8109054e020425e87751a4e3fa42ab856509e21b343a0823b0dfd0a9e085838719ee04241f88341035e02ac2318483005617b401b86670ba2130425c82a7018d042e08584ca854f07ccacb410b870e02ac151846309060fc42f6889507a2042c41e883f062604cca0684b90b9e03b43338fc7269a14f4251846b054e1e6a085c0ab070e0a8c44a83d108c6120c1f8802b006e218c67b834101960aac61a8fff0ab227f429e85390216565c26084030dfd132e055846309060fc401b838710c622941ac8cf70682032c31680650a6e14ec298810b0996156427a45b994be2bec5928afe8ab3071c063869903fd13d6015803710c609bc9c944cb87e217b4055838704760efc26089fd1a5e1bfc3b0840388063a54235410b8bda020425e8d2709de13c408587750aca132c0ff8741038e1bfa265c1f32a5216447e380c686b300ac1ac939285470fc432882a31965120e1f8838711a20d5c35c889f03620a8a231c0370585114643186388827031c1a143d187e23ec433583ee86eb0ef457c435791ba35841f786b88587218c594874c803f00ac00f8a5b18162b9200fc02b003e4e4c52c871515a902a620e8f41058611aa02bcc3529b500de02b836d15222a2c2f1802b015652b45b187010e1a1c545498a95006e2a6202bc0ab14a602a41898a5514be0d5c2f68a5b00ae325c5354357815602a452f8a5306ae015c5354359826620f438088f91e2248aa02bc023070e0fc446886b9113e50f40d8805708250d5e055831314aa325c4fa8a5b0c5e5032151c475054e1942054c0ab14b250740558a5901522f5c1c380ab19ee02d4530870f14ce2ee452f8a59005629743648daa815302ac1f8838706820d0c0f981fb018e02a47ff411f89461a6438e84bb1a4213bc08f84f281531a640478a6714b200ac5eb8b750e02298c690822d023e132a02eccfd002100c64e5803113d601744d985e7005616ec435405d815226dc4e5835913be00cc02e40a9939600c44f580a909e9041637686fa80bb00c44f5874700ba273a01bc69511f200da054c0310bb227aa01bc08f126a3ffa01ac8d1082d00ce39584c10bda03aa018c031138e0d644ef872713ae00cc01182d111aa274c4dd89cb08b20a8c4d940338152273c4eb89ef0c76216401b9105139500c605489cf06b2277c01a8033137e21844eb803113664df44dd830506ba0d5a018c031006606a41b385df020902a61ac89df21120d644ef837513a600bc34e80a886eb236c4e388cd13de275c444863518b226fa1acc35910be26fa1acc35906ea0f444e7845108c6276c3838d11136d118e1e889cf06b20dd46af445187a2273c1ac83750dc61a0c6af89da86b300ac4f5874706ea0f444e7835913de120c2f889b30b72118c4f1868b0ab219dc4db8391137e0dd41e889cf006a00cc4e0835713760c3422889c28cef1d1c38686e28ab315642ec89b68ab326fc1b185588b7327ac4e385b913d6275c93289ca8be327ac2dd8cb913ad118e3df84628b770dbc4df448393ce16ec4d9848316e916ee2dd89b70d86)) (q (ReplayFast.packedGroup 6 0x187c16d806f017a104432382a3157244a48988a4107920e3c4528fb10f16032c7cd42db80522bb4424861f05b6218c0458247151e216c52e8a770a4e0d7c1918ab910160b8c62c866f08910b6e431808b0052091c6998a8f14ba2bb44168ff300de0c8c53b8ab903c60b8c4a183c9088d095e0428863011600a41238d33151e2bb452e898f05b620bc2448ff3205601bc1918a7715720b8c7248a1d12862bbc52083c90d3a0e242eb8adb2006095c3e9883f12390e2617181e312860f5c1ea835f1dc20cb624e84fe85b70214431808b151e216c12382db00de02f4196857911c6191c1518ab90a4218342f78cc5078e172c31790608547016c46d838907e20a8c8b281750d71191e431808b00b6091c52e802915da2bc49f583af15710cb6547808505b601bc05e841110c6022c42d832d151e021416d806f017a1044431808b10b6183434e937d043e290497589e115b50b6e0428863011600a41238a8f10b62bb44248a5d0a4e0c8c55c880b05b64fac578869d18b2087c7f7416182c237a2191c86311b60c8a290ca41048e1ffc52e44c383c621ea123c521010a1af45208aeb09861ca402d8acb151e44fc56d85eb1e46130432384c90d82172c0ce82470cce159494045218d7a2904261872901b62ae42908aca89871cfc57780db15722b2c35e8a410986148645488cd0a4236ec56d8a77166e2a3a261c863011602143d2885715d62b2c35e8a4101b62ae40148aed0452263c3c78a7700de207a06dc3930e7e063a014c02901b6236c55c43ab8916130a06dc02901b6233404242f990b6444a16dcaef10ae0b6a06dc8a901b606d402d80cc81b7016c32a8aef0d2a1c6c06d879d02fe3d9c3c183aa81b72b6c17c953b15d6290406d8a8e85f31954577871b15b621644548fef05f212244574655951e218c04587a511523fbc8ce4029a106290454786d700b6357c57580291572420c5208655118e0ff45798adb151e44a452e8883146229da32ac62f1abe1954547460f8c1e3af232acadb21062b2c52092eb1fe1183e10189948053183c79b90831abe1ccc0158acb11c6290456d82d114ee2a3c18289b100522bc48938ef10c5e2bbc63788c71a32109432a460f8c1e2a3a306c4110c19130e2618b488c1f2bac8418d5f1596183c52046d795d6357c565860f95b63fbc886432395ea022c58b8f4b101a021429f87e307fa2a3c42d8323065b16b45784323901a3d2c547806f07c2016c233901b0f160eec0ba8651072a0cb217dc08100fa0a2a05cc8d1113e228419191550dce220457386d7017230d43cc817515ae2a6c30788c1085e0bec1c893548c1f008c936828b0ac2363473f93148173234405c860e8daf31bc36b46e798e2483c36bcb7f118d0c8e468889f114202e4191460f80461ad2191c60f08422a6c0118af500560c8a35ac973113d0c8e56b857d0645183e468842f16322c74589879f0d16183c5418385153623bc534460f80462bd458c888d00562b5c2be93cb162502e646888a10c3e227c3b28bff20362c2c0ac817501722a0c3078b3316262b5c58086d71b3e39bc35a46d780462bd42be846f16261a0c4ae8a1d14d20e4452646b59652192c3cd460f91a20d2675e899508422dfc2ae8561083d02e60118af511a22b5c2be88a1203605e40ac8bff1616187c44f8765163a39b405c8b130d3a105c3e78d171d7a49b440a8e7f1f5102e656b802b0d061c0c358849b093a2f8c0ea8349070e0e140778a4d14d2168c05c87528b8714c463a88c487f305e41fc83428b7f2f7497d45af872626f22cec79d0f4a3e5c04245398a7225543bb456f8b86199a1b7c929119a016c1b78e63070503ce1f880f287b30e2c95f43c78dce183a1cdc3c715c90dbe1458011272e231a18ec31d14d90c961e785bc85bf0b7c3888f6e85bf299c3838b10856b0dbc437426d900a0492124c69728ae1b5a117c19d1a4501e60bf807883e31a6434d80c6838f1a644204165963229fc1b18a96824f049c0928247073501e603c8b188263250449e847903ba014c09885f0813f0e843db83e707d207c404f889903fa09b40b282450f6e225c44c923b0ade1b442df84a501a1027e55883e7150607c40f6809f14d105960118b2110761a5c34a8699038e2c64589936b01a2221c3d78c630c2d027e0158a9b060a2ac43db8023164205940f88249013e224c61a878d112a2c640a3859d045e221c58986170af23bc2124c023164220f434b86950d321a6c58c8b1301a2221c3d782b5078107c63db8899112e027c34b86950d321a6c12480d10b7e1b620b2ca9b060a0c7c11482bb03aa376c18f8ab1045222d44f2802327462c840f8824502ca2c4c16f8b1d0d6a2ee45b68b19260e2204034416580464e8c54d8b21041e05945dc85af1589059654d820f15620c7c11489e503e207f41468ad703aa0c1415d802316422c742db870b046e0c941948de302ca0f6449788f700850b7e3f48ab10b3a00ac16f48b593ca1edc3cb8799112e23240fe459d8d2a1edc04f8893186a1e5c3cc8895112e08bc0a393470c32185c6bc831b283209142ad94af07890b7e54d8305063e08a415d8ab1004607544f288b5064a0ca40b282df0b3a07c60f888c9176a2f822cec02315621edc0ea87e904520c7c59081fd051a2b5c58088e1086e167216fc31f0452279455889a705be) (ReplayFast.packedGroup 6 0x33406d80911516082c544805b000a003c0d68a8f0afa201caa0420b82862a2c02d80db001e024439980cd050e17ac09a820a82872a2c06d800f028604d410b820b1511085e06d8a8b00b600140078a8f035a15f41d79540828717ac06d8a950122294c545805b1532001451b8a91001e2a3c0a18437042e01bc3348a9d04162334aa680fc842f001406d8a8b001e06b4547857d2a81050e54580db001e06b4547857d000a2a2421a954081b7016c002814301221c9c06d8e17093e0e620a1c0db000a1c9c92e821681b704d406d802302862a24545820b9522001451b81ad1c25050e06d80230c92001454581ad074e550206dc20b1e121fa409a8a8d01222a2c70680db028606b422980052a81036e5458a91000a28dc06d806f144629b40d68df481b72a747858a8681232a440488cd91512036c546830914da01c403788cd180e2a1a184ca8b0122336454480db151a2a440028a371bea06b45119399150d036e06d820b80b62a6206dc09101b6336454440db81221fa400280db093e29b206dca8b036a2a4c5488229000a28dc4bd878e8123001451b8a8b001e2a3c2be8a91035a024450e8a6c81232a2c0078a8f01b61cfc5488005146e179402d8a95181a36ec03785eb119a19a409a8358800b001465e805b15322a444668091001e342c54740919e66001600288cd0122420c54940919516016c54c839714a61c441c78a6d03c60014466839515120d6c01580f912f641ac54a8683012240d438881e305c6126c11c804311e20c2c2ec409183c6082c749400595161e4c54783951512016c54c839714a60b8c1c78a6d06b603e44bd8a9d096a033454981e30e221e2c1d0800507aa0f5c196805b072e0e3c0668a9301221a2454c8a5314da078c388903481230d6c1c78a6d153a0e5c5298a8b00b60e543c984b5019a2a4c0f1802b12f606b4547857d15321c4407c8a8905c61e2c00283d507ae0244194830b0fea289435b8687078d0246185830906421fd42d3400594da294c545805b019a2a4c54e8aad111215f454c8a910122342c63386db0d3a1c9c174800509822a323c5ca890f1629b23c9c3951512016c54c839714a60b8c1c78a6d06b6008c511878b90fa2a1a3bbc719040518463088bcc86af10a421380110f961df45e6855d0ebe0eb444f42a187ce0c4c35c835727e205bc0e182a08ea74934011893307ce0c4c6cc86b924ce0d5c9f8838b1a5d1c1e26092c084631c6482a87c504610b260fc8c35207a0b2210ac215080e0d4a381cc7b00211b9e251813283e307c47f544ff81f21b045828abf162200ac56888cd1ec20b7c8878a9514fa0d7427f46d78fae2e2227fca7d060a298c58281e3157e266c51294971c7e28a44b584fe8d832afc56886c12b32291a360c8cd1abe2bec2f281a900462bbc31083890cf119be18290da85df0e4464d41cf968e0bbc33781cf1f1919be0e78b4700b62cbc3ce83f117ba0f848df8537173a4dd417b87b885df19bc3d782ee8cdf2d1c83e805b165e2374454866f28861b045ee8067114e1e3469f8c3907de29f2360cb4700b62cbc46e8793114e0fc41f091bf0f722e72337cb4711ba1e7433742ef968e23743ce82ef288619be17b839129fa2f743c9808c85df2d1c02d8b2f11524dac46e822905de1e4c45383f107c246fc5ce884703ad0bbe114907d11ba2f7403388a70f1a34fc61c83ef14fd073e4548b4718fa05b4315805b165e1e3469f866f0f5e2bbc31a81751b9e1e549b588dd289e2e7417781cf07fa01a2337cb0f23962b4a17cc40b05f1195600c88048c8f14a42cf460d861a38922cece2b06022e24409458f9b9229122bac023005215f451b8e031469153e4308eae87db1c9c84485eb0982234c360415d9c26291a04dc09b02ba04e215fc0871d0e129c1f64209804608220dcc981010905c60b881b8830f2c1453193c11621001642c85d709b20afc0c38c590a9e00122a4c79d198605fa293d0b51d6d148642f870318f23d1c3f885f1209913ae42f8dc8898b008c34e87cf0dee1bd425f84bb1d6e112616584ea888f006c2628d8c88871a642c78e9688631a6424286d0862b0c54751439b87362bfa1e3c0bb0182213a1c4cafb06be2b821b8cafd15c60d7e31d8631010a008c0144323918e230c3e58d9e85b7109421842a395860da454c424f9226093c3d2854884af3b4c57d42478e7a15d427c41958722110a0c6cb5715fd022e0c68195025500a60148aed048e2974045805b15e60a8c55c82e304ae2bc40bf8dc084af016c579824714ba0a8c55c82e304ae2bac466802905b6227c45086b90f1605e41918a7700de3e6c05e8a8f071e0ffc85d8a408647095c46682db0d72056444f87651596016c579824714ba0a8c55c808b00522bb44c781e306e231ac1e583d5151e289471384fe85b7091c52e82a31572022c0148aed07920b6c3b28789207a29dc0f1837118d50b6e1238a5d05462ae412b88cd04462f4c0a78aef05b629dc0378a1501790b6e0148aed04ae23341118bd3029e2bbc34183c900b62bcc1518ab90116091c52e8a8f06e20b8c89e844507fa1672151c25715d60a8c372859515962b6c3178a8f221a0c5c52042a3848e29740148aed04ae016c15189a114ed0a8e151825a8117091c01488631a66022a12bcaeb159602141238a5d0052218c547808b04ae))) (q (q (ReplayFast.packedGroup 6 0xdda1dbc7d5085108fe4d7801d0cb20eec02289690806016c511823f0916124428488c517160edc5c1842889230c6c44d83b7063214543b1448b847e0c6c0228969003a19641dd89af02de1244201805b14461bfc245876304fe0edc5b08f970a4d08fe18d804512d2007432c83bb135e05bc248840316ba4a9c11f449188924b1c1e1423f863612e441f805b144612d42aa823f0921155641f8667075d12d602d8a23063601144b489af080614543b183b7092338bc248401d808a25a44d78403096a0c6c2ad801d010215522adc4b51446233446d896900b61d2c2ad856f0b0e12442f0c83f16e1161e51188cd11b61e7401480851112001442d806a8ab720fc03f85650ac61f441d78508896b236c4668969096a1d2c5b944b5808a25a44d784031082164446d88cd00b6288c00e8081216a149c03b83c0880720f425a401d912a26bc4b48045080609fc00e813f0aaa0c6c27083c1014e181a2aac8db119a016c51185270922131c27e449180520214444800510b6124431a824f1d61124624880288a4f142425d84fc8a133fbc014808509232224002885b12b5100e5118029119a021444488db12d2011402d8eb70ade1d8c27d84910916210420183c3025e4e9447185088807288c01480851112001442d840300fa08fc39a84fd9bae1bd2201c029010a2224002885b00be1bfc39a83af8b96174c2f78d22808b288c00d86a5050201144b489af1e8636dc0b7813f0cb2203446684fd0a4d011651182810052001420183af113a3d2c3ce88cd010a22242aa86350089155651180290502100c44e88cd010a2224002885b18cd152629f85310ebd14267f785fe885310a4213801c89fb135c7a444df962205fc9508b0e802b1a9400a42df80b60b7c40e8b050e16298226dc4d90f51133e2558548897f3e0435c44b58d461d3c03b83c4893f2b4c6be8ad08403080450e446595f615f43108a1d148e016c5888b0521a21af4531409fa472119422786350052288c3178881013e16344528b990c2d119610e88cd1589112e3d8835d0896041c1ea87c288a702f4558444f810a2c8220dc50109fa213a20bc84310d62cb42f48033149d0f5e7678196855f0bcc15743c78f463c821d9c4df02490ebe3528dc2866720f409983330b0d036e34a95850e3a113c28940298052036c5658ab915d62bd46728a8e872b233c3a9438f8d2a3acc3bb929486af1efc467835711890d668aa8b88814323448aa8c6f0141036e0148af501b629dc4238aeb1596178c6a38a8e86531cdc0ab430b91ba0f8421085c5118a1cec82c88031e610c261f088d10842457c4628bc50e750afe46881419cde39b40a042b5965a2dd2150c8d10f062ffc5ee8bd3094e092210ec8d12565082e442880484071a9435187590aba156c3f58eda81b7082c06d8af1066e2bcc575820300522bd410e869d0542093432d917f15d90a8606d8af1066e2bcc10e82bf151e2bac101802906522bd210ec3590611082e575820301b62bc419b802915ea2344015872104164cba06dc02915ea036c596802b151e0a846518a4080bb235c02e841b1711017646b915900b9036e015821d01b600a49978af4843b2a3c1c782b50e860872150c029006e2bd206dcaeb00522bd42f480da843b0c2c1508aa5043a117c3e28af708220eba10ec8dd06161c040148af510f21bf41ca8aed043a1c4c52e43af80523b3457a43958dfa1bd4350841704410a8646e82a11a890e3e5798309057e0d621b7c02b265d0ad65478aeb00522bd4260803706b229042f482b486b32bbc0148af506161c24579430b80522bd457787050e1a0c2c576433787e2374a196c59105023b2a194cdfd14b90c860b58da6863b538c6d34319883a0cda142c07705090afe3f4802915ea19840148af50e2a29741c282be86170ecc52e430980522bd457594ad159507c60fc81f1172d08f620485bc84370e2c39b8b3e840700a457a85e31595036e01b8a40814b2bb40118b0c80db0c6c920957300da0f12039c391018a048a00ac3192a01004e38e86950046080c05280730336049c0098b4503f2136c25384a302662104053903d068d004e34a871d04060294039819b024e10a421283fd0026052c4548b8f0046086c06d8e4d10c208f42558509002908f643092eb1d5e333a10dc02311522e3c1844127908a048626085910ba5004e38e8695014a01cc21484250322066c3ec87c507fa54ec01992e128aa08f4009821b008e10a434a812103da511c4204013aa761f1438e869500e61094023803316521f6416a951f2122049c379959b00261b4a11ec0470066008c38e8e7f0436029c116811f0aed086e019953b28aa4b840238dc500561c7409181250baa049c68684cf002a081c43592e106a62a6a093c02b047a0054255886b15ce2b5c4409006814b1a5438e820318da4ae437a9487247e086c25f84bb0336064421280a5107e029c461831d061654ec0238126863b1c7434a81f921de225c1a340a58e3a1a5437a84bb08ca4ae438e86950dea521c91f819b0322109463684bf0616011ca9d84bb04361c7434a8841014a049e0918127047a133c686430b884a22a45c780230f420c262f0831d16de4962142c3c3042f46bc142420b90c62cc420b892a83db07b438f9102835b364454941438d3a183a048c55506dd0016048805b0286) (ReplayFast.packedGroup 6 0x16c0178b17113605fc0428fef1ced009607a8025003a00045608abf00b6342456140f5804a024c07a846315762ad435e896e81eb0eec406406f8726304a022c1c304a500960008a2300de009404988e3005600740228d7525d212240028839060a0dac53a8a7913ba1af451a4025808a1aa4012800100b601bc79e4025829e288c0148093000200740228d750d5210dc00282df00b601bc466817f01ea47b435a93250c62175c1e4923b096a148c43a81590049053e51180290126000400e804525d21224002808508163104a5440f581262eda022c863008a113c049801d00021224002802b01ea01bc0a7930515be4d44a7c414f80de233421b89c881eb016c00e843710c6011422780f5000200145698acf15aa23344c6893881eb1b04582409380b6288c014802b02b600040bf8093029e007424480f502d215f4037839905ae0b04466816682d32b5452c8acf02d22ad207ac0f50002024c0a7806f1722024c00e8001091201bc0158a23005215f416b814f01ea056c0bf9305000a059c27f89610302294423d8f0d14f5060642f8e0282cf288c014801d0126053c16f815b00020014042863519c63d420adc14f000200bc1f088db0d69024e0ad8243156a053c567801d15a200044c38a23005200ac2d58489000a2b340b3817f15aa024c2f58c5514e60c1427585890b1614820b3c005030606e20adca23005200042be806f02b629fc57e8621143a06cc524415b80de288c014814f003a056c2328a7c82b7394c00283bb101a288c01480851afa18d4abb8aba829f06d40a7925d029e288c014802b003a0004244817f02b615f403789b511360b5c042935b07fa3b5a0adc01d0002260c002414f836a3d7c0a7806f0731053e2f7826500b65664066406b90721a14a34401d800a00740358821119a124c317814f131a0a0c0ad933f15b9056e0378a23005600042448005005218842be931d005215f443089dd03a228d4522830502b5053e03588cd162e01bc051d06b07324482035c05b1446000403580a311b60f8406686b481470014042885b00b6288c01480010912028c2cb8aba8147016c002808510b60004051406b810a007466c806f144600a42be804514e22aec03586bd0325028e0bf87e6808b016c000848902fe0f94002401d944600a4002801d156a2b340dc800100b6007403788cd008a282479e4045800a20845648861119a059c511900900520a0c7a78e70803b016c00e403f99aa0ae200ec03f008a00740424045884223544a4401d800205fc5118489000a216c00e403f944600144718ac9007e44cc8048b78807f0014121806f14e62b245118a5900022b4c0148ad521a22b3c07d845c803b151c4574001944600a400e80a3010a2224002885b008a00047a5805b007e060445283bb029d060601f8a230052007405180851112001442d80450b2200047a5805b0302138434e895a830348ec351850f1ca221020a7c59112b622bc34e88010f3a138411092a6814723345ae83b70dae231a01fc8630c5e028c01f844e8147011400e859100023d2c0378a230052001431a8a791576028c452889f0776297c2db8afb0d3a20042708221098e202443982e8814700140008f4b144600a431a8abb0816222442d88b107d6011400e859100b6288c3ce824f0d3a21041d891fc803b00047a58a2300520014051801d0c3e1964466808511123164035cab50c422aea00ec0a31446238c0008f4b00b600a400e83bb0cb223340428f09111201ac4ad879d0d3a1d6c444911a803b028c0008f4b00b6288c002801d0302233425a8d3b029d06060518a23005200140428ce3144600a404288891e1200740008f4b008a2ad455b8abb157e175c34e8801116e01ac255879d09f900760518a2300023d2c037805b000a218c36d801d1502170422788cd0412196444f8223232200943ce8e37075a1522012ca510e16217ca4e401d80b60094466889f04460f24291801c8147288c3178fef007f2e2c46683b7118d007602d8005004a2334233801d156a2b3c1da8a58804b1b6c284401d80b61b6c471802908ce0b7c2848025000a217c00e8997157a2b7c57c8a610bae083ca75911301760ff420484071c6e00fc34786e2803b0014341801d014603e40ac8ab71576295c2eb911d1bd630a4493877303010566182885f06ba0ed452f8a5b0bae249c10a8d530c8615643d8845b17e1028e00283050056052c839832712de02fc5938a32804b0e6c07a8250803b009c01290348003007432c83bb0f06016c037804512d226bc201816f144608fc25f88410af216441e2874b06ee028c17682df25d210a42a18b8b0c5e0ff45db81590eca00a40158005096a000424584910d060c4441c40019062439c1d784b7000214545398a750bae038461445159bd6296452d8a570bae0d7440743af90622af41d78a7a896f20c425b8a7114a23ed476e44b79bd61e6c52c4491a5d2124424544b595a22b8457d84ff221a291a248c02b0d0620e425b8fbb17c60c1418794c114a227643fa448ba6a22af453d8b05075f29841ae8edc86ef288c014808511123fbc7848c98847f26bc00e865902de25a402d883f047e1d2c1e182d5076e0ddc245807f0aca158c1d7448b8e96288c3f2856f0bc10dde5118029047e26bc00e865902de25a43a583c3076e021444483fd0f3a)) (q (ReplayFast.packedGroup 6 0x2c0c2279393266e1c1420b8b14800b0d640504001800a012400e800f005e1cfc39c8807001e22a402d8b8f009200bc393801d00560c5c9758001004a092c53a4025a5d600ac4548b8f000201ac97480230052013c0128a3e809f449c0374001800202f4186804f003901be1008adc80b7003c00e90df001e01240178739003a1b9439388d50bd6319439f8001017a0c3401180290056024c0c386b507923cf42be837f1a6e064a017c01d11aa43ac615801d000202f418688a900562e3c017804f8c5e1654042402f80de22a45c7801d000202f446a80230056016c0c78393009e1ad422682511f2e00bc5648acf15a624ec6a8402f9cbe0334893802e809f00744548b8f05a24bac03788d50056013c7e892e900d6187c7409275004b024c8938575004a2912037c8a9171e00741688a7506d629cc53c864d0bae092a024c01d001e235401188a90056000407d87331abe0b445c780051b8a033c024808500de29d48938a34810b0074049862f06e20284778838880df00741688049043a187c011802920e619b400e82d111522e3c00280011b8a4bac01580490b5e008c0498861224e55bc34a85b30956363c37d81cb139901264548b8f000a4bac0118ac9147a40245e0400f8092003c784802b003a000405e8cd9074e2402007c049001e3fbc051808480d7003c48a4049803a0b9404293430bd600ac00080bd00de10d4480402f9466434452240258d06291a00ec01d0092009455b814b1476177c00280dd10c2118c00080bd10c627d422780231cce00a200ec01d005e03e40a7402f803a01ac0128001017a00141ff8e4c803b0014017835d000202f41e58c1b009201ac4318091089e008c01483ff003a37141af88611ac6160c62d81590296291c109873f0f9217541434159800202f400283ff005e0d744308c5b040e0f2c00e872902b20e5c015833103aa2d420acc8630122113c00e8729000202f400283ff005e0d744308c5b040e008c0148583009201ac6e28093050e17542a784ab0df600ac809414f804a28fc0a5c6bd0039028e0028001082502460028001017a0ffc0488025003a01ac00086bd1c99024e00080bd10c62244445814e805f01ac0128a75003a0124431802f089e008c35e8978805f0014035802514ea21841b58001217d0076051802b0126007401740a38056024c466806b014500be012800500b60e2425a401d800200ac0498023005201ac36d801d03020e7200ec023004a00bc00e4093800a01ac0008093017900960ad814b004617ac035815914e2295c46682872112357c0128701157e390455e415982b600ac0a585eb000a016c03588cd2112357c43f839902b2217c27f4159804600a40358005000202f44488dc500b613fc4f686c902b1056e729814b82b601ac00080bd000a021442d802b120206cc0a5873f1116246c2f58dc509821324611415b80b600040428049001e00a431a8918829f00a4011844e81fb1a2c8ad40cd94b62b8c95b8ae480d7053c0354087804600a2035c06b02b61ccc1c68ced010e07e4a91406b80b6056c07e806b019a23346af801c82b703f40358001017a056c55f8b05148e0014a44836702ba298c02d84de82bb000405e830d071a3c8c88a8ae082b703f40ae802902b600ac2be806b260a122400080bd0c1a00120aec06b001d056e2fa815b071a31547918a3d0baa238c804826882b7296400080bd26de164c00080bd1dbe001207ec06b000202f40a78005061a059c07e8ad1147a4dbc42f9115159217ac62a94e081fb01ac0078029029e033c0b48ced001e00ac01481690afa016c00080bd000a0c34448817f02ba03f41fe815b0305064e42f858e8307012455f8a6317622c420aec0490c4206040ae8abe830315f400080bd000a0c34448815a82ff000405e802911220124042891b26b6309a0b4c049000202f400288cd08aa02120b3c06b001e053c0028001017a0d6c2c98f2319da2334644808482b7217c0acc2411071033e0008733019d053e0f38001017a0214445806b0092003c01486351f7d03d603080cb067101c62e5822f0b9d01ae488937d00d6016c000807114b62adc0248ae5017a28fc8ef800480e301ac55b804900b62b9400080bd1c2a262c038917d119a17540428ac926fa28fc00281a918b218fc32080f50ada189433f40f586ce06a40838325206101ae2d5937d25d6053c471804906be01ac38d8695000a218407a88cd00e225fc5fd82e880d716ac9be92eb029e238c024835f00d628f45e0800480d701ac0a78029009218849be835f157a384c522406b829e00a402487270b564df49758001017a2244471802b06be218c0ac844f009e0014186886100d50566024872700b60d7c2d5885909b6133c2d9414f804603d6042809190b201241af80011e1602f2024c001012203e412a800101ea1d5404880f901ea0124431814f07da113a0a7c001017a00146d18abb00b62bfc445885b029e38cc00080bd111605fc34e821e829f256457d40f581ea3c8c04880f900020e343ee40f595ba000404880f9199d024652186bd01ea2334521809120d62bea07ac0f514f2297c02d86131576000405e8ffd010903d6521937d01222bea049cb530109024652186db00021af43aa402f919a119a012c0010d95007600088cd0121000601280f5003a024c97480010912) (q (ReplayFast.packedGroup 6 0x113c0b4840504d2060431a862f110e1aa4100846d02663a7c263815b1f420e74392820702be316a236c40304cb0b3420188410d3e50bc402946f141a1194132845d086a40f426e8066850f02441434417885e105c00843a3829e3c246de436b88b203721b2c405064705a4180c8dd05f7227c44e843517b9030606086a90396169c357832a850f0a1c22742c7910e2f7a0dac3a104a1069e0b4830701f220ac0c0889f207a227435d843482ab06640aa419f940a033a0c8c1a7034a1f0a092c1e701f1024607d86a90326233c3b2819f0baa0124077805d0b3a0c0409288c3118a0e0c5c4805f058e1c1c408873d0121049646783010b3a01743e687c51712004404885c50f5a03b402381910b2236b46cc812b024a05ec1c58d9a833f021c35481cb0afa05744468193119e1a140cf87c5036a053c2ce821f058b094441c419f919e3a0c46781810eca0b1446288c305f6067c97442fb810e188446782fb17110b160c080870c42233c3b282c5029e01745ae88c5070610ac17dd03325450b163b285ab064603e40cf82c5019d06d635481930302021c31085d7039605740da86ab1a6106d63e280cf010e06042eb85ab04d206d47b884af0b0616d4321879d0d0a05fc370848302b50b16043888d0b0644740ad419f919e3acc94a82fb033e0b140084323810e160c46786850eca227c01583e7062f114c1288e7c842f12bc803419382ba05643b380cc827b1124110875d0ec6006c3c4855d08f104de3a38e42802703e40098a7905064994539406d8b220cb472e8f42802703e453c90b901f229e401581931502021c25a8b75265e0d6c8dd827114fa1c041a4804703da00cc53a8a730c4204f40368a7f111a004a036c075035e46246f28f5c8027064c07c8a7900562a045ba8a7d265e1c041a484b5237609c4023813d115200cc5c78a7306d629d41ad8c1f0d2a004c0f6837f14da021c53f8217026e01b4537413d8d2a0eb409e822c80db011c0368877094e0aa660a8010826f188407c82a90d221a4c18b81370bf50c5e31080f912ee17c449e8e9b0a9a11f2154c30d0745064e01580f9064629ec154886b2726308418b81930e0a29440198a7c85530c8c46b80f906b646ec13882f7008e1cf467d8cb7234a46d4154846c864700ac07c872f00ba2cb4191836510d512de53c90b901f100b61818dc507c200b225ac74d01f10d9607c828305f6235c8dd827105ee0b6c381415f82be056c1b28182892703ec015814f0302188477a44918e46164402b448f9b222afa1d5c4c70755123622f943a875b1f641d6430b80ba0c2a1cbc8d1072d122e03090f6891317d431640178bea005a0a9c5f502a512162fa8e7e88f717d428f44798bea146a0aac5f502a900a630d802888cf185401444658c2e00a2068c0d1005105160a2802888c3180c014445d8c5600a2226c60b0051051e0a38028829b053401444478c1200a221ac629005110be32b80288853145c01444178ca600a220ac5190051104e2888028848b091401444038b1a00a21fdc69f0036131c17443ed8ce626e20efcbf503bd0bfe2f682fe87571a8c1d5408988c202221f2c4851c6900f6395803c87c706340c040578066015a1ddc209091d098e13180fa876f082465043b184123eca017c591005d0ebe398863c81871494061421590be08521d6c081088d0c8e46b8322874f01942df410d891a0432087c737021d03a639580e8804f0194a124009804e00221cfc2091e15024e32e8092873b1a7c953439990b63aea162c7c705890e5e1f884148727373c217438d85a6206a1c4c69d17350dfe39b9572845b1c7411643778d3a458a1b8c84b08f107c61c581f085470a8c0ac43678f0e1bba1afc6a110890d7650f815a86b3335c07d43578d2a196a1a4d54f01f10ce64988180864f219c0a7432598d2114a18bd2e701f10bb6a1a815c85cf508406642e59e2603ea16fd389089d0b5e95a818085a33f6c22742cf967a03ea160cb4301f10aee7fc8182854b1864014429f8c3a00a2147c159019e060c38580f6805f2014017428793ea056a000c001165d0596000816485070004a2a427180020aea137c001125509a600088808173000405c426580023e1a12ac0010691094e00084d484a30004173404b8002012a127c0012871092e000826e835700040d5424180020b3a077c00101dd03de00080f6847f0004a33422f80025252111c00109c5087e000936284330004983420980023f0a100c0012745079e0008b3a83a300045d741cb80024dca0e1c001273d06e600092e0836b000498b41b380024bda0c9c0011f11063e0008d1c830f00041cf4183800229a20c0c001160105fe00089a682d300045624167800223820aec0011631056e0008a9a82b3000458e414f80022b9a0a5c001177d03ee0008ad681f3000454140dd80022932067c001162503360008b0a817b00043a040a380022cca04ec583013a17ea049c4bd0431024600086e8810b2e2445f894680471efc1ab88cf0efa320c6cc802307e6170c5ee4023919e320c042877d06ae1efc011817b07f60a9414f861123fa1a8c68d921e810b1df446783570f7e32d444f91650b8640f2037c705295901ae000838115361e04562405b80022a6c1478ae6809f18bc2fc404980022ca2017c0c5016500963e68010803b0f8c1388eda801f) (ReplayFast.packedGroup 6 0xa4c0ae80cf07c2229422e843500ce07dc1d3827529aa030661d883d01820f02149c0010436114a029c7650c3e14ac313889d114a059c1e487e9074a0a4c029430182ba033c34588a926b603ec01582c6852f00040ae8887060222a410c8296860748e444f843524750c060c1815d019e056c1078d85019e060c3858159001222a49ad80fb005605743b2868b058e0c0214bc50702b5086e5f3815a84171c6434a810d075e0a140d3c69b1dc5067e067815902ba060c9d9815a823b188c0ad410d8d2a1c7c7c940098012037408681690436060c1be820b030206a44158823012203ec077811d01f2240405f8297033e14ac29485a0833f067c3f48181106e05fc02986271439067e0c08453106e1d9419181b2823b082c227810d012203343b281a70122033400480ef01f61d9408e86950e321b4424b88371046167c30f8c9304a10476105844f02ba033c502820b089e000404880cd033e07ec086816903021d941fe840508a6324c623816f023a0e8a0cfc091019a0434105815d0eca4154067819f089d086e048820b021a05a40c0800901ba20dc066876501f6086c07c830706e602fc229830303aa0c8c62488a4867b11741d1430381f203ec06e8181060648ec45283238c3e2872181c181143a187c31081b30e621b6436984a50a5e20ec34d80d10051086e00480ef01f60244105844f021a05a44158837104603343b2835703f2000410d82879c66114a10dcc931b4e187c484420b80120c0c04880cd0eca056c128830501f2082c0fc8c9307ce369c9f886f929c653b403286be8417056c18280f904a204340048303030e0f9c0cbc34306820276a71839c801303ec41a8303012203340ae8765001201240cb815b04a20c1404e80f8832f113c3b28091019a00242ea8049020a00044158831032e318c0eec5910b9a1eb410541978122033434d844f0eca00240248181020a033c181815d1082286420141058d2a1c7417e82b909820412061c2830436057a004c10d06060244066818102ba0024061844f032e18842019585019e067e10c8a04832f0244061844f021a03340ae81dd032e08640cf4241880656120cfc76b02b220dc41187650b3e125c04b819e83bb20dc4118646832f113c0b480cd03021d9410c819701f207743f481a782ce24cc0d3845283bb20ac3bc832312a5065e227882b032e0602061c009012203340ae87650186077407c40c3906a0c0c128809d810e0f9c64984430ffa39cc0ad818302b2027406580c7091214ec8ba409d87ce144c6d388412b0a1b1c0678241117900264158837104620c40488181029e09a4061844f010e18842cf809d0a5216140ad830f0011030e0ee80f9012204344548269029e20ac41b8823019a06043b282871926030c30f89e8850f09a40b4882b20c2114a061c5b30a8a324c499861f02ce167c3f4858501850776182815a80a7014c4ab8778839309a46ea844e821b09440e48303012203343b2815b060a03e487083db070e217434680a900c64894452810d050e0e720e4c15b060a03e412887651926056c04880cd04a20c1407c83db0eca07245f7919f089e01e40ee84d9029e144c2c882b182f253b20eec45d048a53b418a41c982b602440668251060a03e478c818306061d948cf95850391072e732814e839305640ae81c7a766033a0c9c2691af9047641588311d1103060688447038d02463b286a903260304229809111ba3cc2048c1dd10560574048844f0ede1db40c08219023a065e18f8124823b1d940ae86a90326024407d80c103ba08640b4883708a6072c22780f91926187c0cb82b11b4e02d408e80ef0b4504766d380b50eca324c30f83e7105620dc18186a9071652cc08e815b03060c3c188833d0036345435481cb0b46169c02486ab1952033c39181c8867b06040bf80c708ee17c4195c8871da21ed419542b188a603e41f3830302ba113c443833d021a0e741d4816f02d2113c0c0815b0562019c4c08434856305a422793af03ea10cc1588364875305bc00b81ef074710d4033436582b60c44187816f10561aa40c0817f03fe0194244836501a1065e06084530eca324c1f3815d0122077410c830306820d0c1fc810d073a538c0cb8067086a054c00b80c6873b3b6c88c8044832f056c188830f06060d0c1a081691056113c443818102fe0a740f78197018e0ac41b2c4770be20cae20785a90b79043603e804502190a1e0a9843483bb1aa407d81cb02ba024422781930d0a1d940ee935b058e0a1c1808218850f0574048844f033e077607d815d01220a1c2be844f0d52072c443868503b90a1e35480fb03960574048844f110e1a141d180c108a61d94143801d8806324c189942f1082117421a869f00ce0344013801d141a105c16642878d52064c07d815d050e03e2092c16901f2221c0bf88b10b520c8c3da8191099604948594323910e103c3ba88b0850f100c135876f0eda05fc3b281b501ba0c8c05f86a903960dcc4b58de3133a132c35786c30b4909ae07781b58e46015a09dc18101ba22ec16640c18d5203ec0e5815d0122113c44381930ede1db4342818102fe1d940da82870c6a190431f839d01f20d9406085bd04d604ec0eec201107104ee2c081dd0a7a248c09d83a883bb0f4c1d240c18cee13d4060832b03ba1b321cec44f02ba467c0b48405033e))))) (q (q (q (ReplayFast.packedGroup 6 0xff416f8165110e01e410088b0813f0bbc16f878302ca0a0c00c80f906c2037461a81b100f20fd40ac8201086e0d6c2378181112a027a1d2c0ed0745027e4438623115e027c22943a38bda2e1a177c2830f1a0aa2165c0470e6e377a0e5c01905061e340e5801306c60aa661a83f50171072e3c68765003209c414182df05520b2c0ac80f906c2037439b878302ca01e40e582d9808e020401984bd0bda11a427b82d90ad21fda175cc87019d0b2e3c182a9237609c417285e300561e34419801906c60b7c0b28b7514fa00cc7328a74856b0fd417742a9a90a0602012c8d705ee463c5d28024852310a43ad41bd8d2a336a09bc14708c9046e209846681170fd40ab407b81da06bca8f808b085e068200cc15b00f620cc8dd8a9104e200640198a9502233b0417240198506056c8dd8019036206bc138804706b604441bf8737021e019c08d81bc822304440ad401982b601ec4198a6d108e04dc54a82b50032056c8dd8271008e0a0c1ad85ed04bf3bec5c3422d9b3619520dec15b00f620cc54a8a6d108e0ad209bc01902b646ec13882830e5604dc0cec37f099904de0ad91bb04e200cc088cb2d00f620cc08881368033056c03d88331522044417285e3003204de8bf82e680e717b4201812d1e7200a46928ebf09e100660ad91bb152209c417285e300f620cc0238a6d108e0d6c5ba8a9503da056c8dd8a91050609c417285e300f6011c3a38033064e04d47068019045a3a9c039407b82b646ec138807b05061e340cc88dd08e101ee141827102b646ec1ad873d00f6011c17b82610382486c8e18136833301ec39e82f705a611a43e380e882ab1cf417b80810ae61064234413780f6011c17b873d04c207043f48437052230fc23a808d23c206bc70e411182b646ec138804705060d6c08882f70e7a01ec46b82db19f609846ce81c1231e1e348e1411b983e0aa2088c28302b646ec09b8a9104e202cc1ae8a8b295a056a059c8d10362021c023837f0e6e08740878c3500ce055c0d3853709f213cc912883b107a1a6408d81111a320554059413782b62a440438a6d108e04dc05a82e50afa49ea09bca9102b609c41ad8f451eba17b406a8137064d048e0a38028803346ec141825f035e09c403f804706b615a475f85770a6e06f40ce812300c6366c00c80a7016a0664172802b0bba364c3108028837b0b948dd85dd0b5606f496a90370549097e12f855705ca15a475f83a304e246ec2ee8047037b0b941ad9037010e0b7c31d89e90cfa187c0d181bd0549097e41985dd04be551c173425f850609c400882eb2376011c2bb85350a6e16ac14595811d7e20cc1ad87470e6e097c169805f05961d7c0b282710e6e1b4441d88cb08ce0b7c3188dd4874717742d5874701aa0e8c1b1813520bd0e8e2d580d50bb6417a1bcc047094601cc087431f8e161c240c142bb863e0de415d437d9c06056a1b9d3db10710d9600d869f098e164424a4323878220fc23242c7860a0b1a018c0310bf108be1b080dc80a708bc0c1400980a6087c00442b188b203e201fc1811c2605a2004c03f089e0024043815d111a014c067868b04eb15c407d40919b16053a005c16902ba014c067868b007e113c043888d001202440668765119e37cc739817b0912082c2ce815b08a63bdc4f681830e62002a105c0fb0056088a0e4c4871b2d014e04880cd007e113c0438765171a060424b802b01f607f46a6403f812203343b282750d2a00fc07c81c900a607cc38e86d2839302440ae8275007e03e40e48453019a082c3b28133052604740ac42938d2a1c6447986d080a70244004815d110e03ec13a803f01f2072422980530eca03340fe802b1dda1d94149849717190a4e698814e80a722a40c0817f0eca187c45283f102d2101402941c9812200fc07c827501f603343b28313039241540f982b10526187c64942b18af63bb40a742938122033413a86950eca072438c86d1092e07f42cc80fa83fb03bc0828048839300fc07c83130eca024406688a904ea05740ac83e71266324c0b381c92b0a3bb4289885d056107260e58180807f082c13a815d1152024406687650526114c01f8159036607f41918f0903910c8e2018289ab0a0c6c38e83fa83fb0c7c34a871d0da61b444f282890a762264244806102de07f40e283c4807f22a4100827501220574004820b0526114c06687190d2a0c8c0c0803f0c6a274420184e0807f0c8c0668887007d0c8e45480fb0056221c0a782691e1215ec457874510710a4e105802b115208040eb420b8122033413a869511521d9438f820b0da20a4c0b38288852722a4100809104ea1d94105815902ba0a4c2d643018946055c039c1b100e50a4e066810d0d2a1c7c36881a7050b0ff438f86950946055c0ad83f508220a14229420b812203344548275052608043b2815d06020ff438f869502b6104422986d1011e128c920820a8603221c180826911650c060668ed10f3a0ae2149c275012203343b2835701f21c7c34a815d02d20c040ad82930ded0c06454879d05f3080414bc2191da10a4e10382f884eb00240488765052e0a4c13a815d019e064c0668301060f100c454830302ce264c39881a7060e051c068869908621b441d7853b08cd0c1e3988465053e117421a84310a3a5064033855305e61e4213ac7650122033400482970602) (ReplayFast.packedGroup 6 0x313a1d2cb15297233aa1d1c40121a90df675987c519e60d8a02fc8cf185e1f14638838300be1c1a1b1c8cf185e1cb475943618986060a1a6c1b906f9064633c86750a9a15b40c8400f801e2c321a4c98102b500a62098029013f027c0a687c0864f051c61a42e9963e10145574115822a28e2173c3130292135c6ec42e5810e11ec2ae855f2ac10b7e26c88af0c6a2b72156c2ad19250b6e55d8af91522210c5b240818c6218d4574407d810e020403e9119299a054c35342d9954e3be471942d3a0c241fc45742c19bfe2a8a15fca19019d0ad69f58182855b0ab445042b19ce22ada156cc7d02cd0a461fb83d8826b09a423183690269057e0af8b4102d109c631b85bc847b101c11e422f8fb633ca0f4c0fb0afa11ca0e7c15b115208048768452835f1c04392895d0305066e0c081af0c6a066a0d7c887019e215c3a181cf115d066e043818102b2113c9ad8435019e55ac6ea814f0c5e100c2338533036604742294199913a2284156846708ca2f4ca9c416587b60c4c1a38343070a34bc76d412d841a01ca08cc6950e3a130417440f785620372068c6950e3a130437d81c105fa037415c82d303aa056c6938e2703f203e204fc14700aa1dfc068402585ee008c46b82db004a1cc40d5809080ab1054351875a803309c4141801900aa03dc0cc88dd011902260bc819a807b0b6409640198506015400c8bdd114a0064141827101ee027c1ad8089007a0b7a044c087091206c40bc8f451eba17542f680d5029e06e41348e70807b04641418019013e09c407b8055008e05641ad82090112117403382f1007a00cc2f681af074e07a40b2862f03b90596138801908ba019c141835b01ee011c1788119007a00cc0d7809f02b217b403d827108ba019c02a8283074e07a410488a917ba027c0b2824f045e09547628010807b0a0c138801908ba019c1788209115204645ee80f700aa011c04f815906b609a40b294c3007a093c0d7825f84aa3b140e54255907a1a8c06883c4845f11740338081083a072c41e8f78807b011c3958c1f0d3a0554a8a8011007a3ad2044c181111218d42448c87036205e40678f451eba00cc2ea808882330a0c00c8bdd013e09c407b805503020d6c1bf80b900ce08040d888a508ba05e47a28f5d0baa17b4044c0d51cce053a00cc06500c609c4117872b099a03dc04f811904e208bc019828304d21cac00c88d104020b7c031804702b202247d881659baa0592117c11905060064468820105be027c13880f70302011c0ac80cf045e18bc31a82690bda100c2338ebf0a5e104c27c84f102ca1c0496c422f813e0464141801900aa23440d9824e845b27d422941afa69e540a0cdc5ed008e097a08cc2830032234410082df013e06040ac84350a6e14ec444863505d6027c0c0863505ca03dc13880470e5600cc279822f029d006604f828304e203dc0c0804700320d6c116861f0a7600ac17282550e5600cc60f8c15029e01240088d93035e02d47ae819b023211bc05083e105be098664b845284ab08b417284350afa027c141801901f2087c067825504c2114c448829105420afc173911d029d0a4604f84530302006422a82de84c3027c1418055030205649128d0305bd095604f80cf043e0b9421a857d0056006407c830501fa0592117c0491f8108b602a889c83db188c22941cb84f2507c18c844d1add067634a8e7a82fb09fc3eb875c82ab1a743e88290822304443ad40e981d201fc0aa41778eb63ddc088c41300cd03ae0cc808c813f00641b182e5013e05dc07b8271008e00641b18013150a0154141835b0e022194160834901d600cc34a837f03da022c0d88a75171a128c1bc80c501aa4b54500845d02f903ae00c836301ee09c414182c1033a0d2204fc27100320d8c02a828306b60bdc53c8013150a23744ea850305f501561ad828304e203dc04f805505ee044201dc0eb00761732098c2f718fa237415a4111808e1cf48d282ab04c103de00c91bb045e03e2039c0e301c2012a02ac1cb01f2027c17393db0eca00641418073010e060402a8165035604442d58005043e028c07d8159019e1e7c446817f0afa18843588e45093a126c25980f71e8e1acc49e834d0262253c2f8411180e6021c02a8165111a072c04f81ab003203e418293db029e06e46c5405583960d6c141809f00e6021c00c80f9060a0b9c9ed88d1135e01541728255036211bc0678421057e114c0a788911c2101ce10082df0396056407c809f05ce4f6c00c827105060c9c03980790356380c3b280fb02fe15ec2c0857f029e00cc29080ce80e70a0c1388019013e072c16f820102b20d6c4d78055022211740394111864e060431a8c87019e00cc116814e80e706c4023811106c217b420183a300e64d842e4846486c3114c0c08c97029d0c9e443888b1112057422989af00aa0bbe0d8845d022108b6626834b010603ea0e5c01906c6027c1a482e502ef52b453c4111828e36dc0be8245018a1054014409f8f0605dc13887370032027c1b1827100262a142088a6f2376072c141835b05de20cc1168327006629f40888a7885df011c17b8c8f01d211a40d883df175908b604f801906c6004c54281651066399453c41778032027c1b1801302ca2a143a3878d0b5a20ca096c5ed008e0e8c1d2812d002208b40bb8bac813f1e343c182ef013e)) (q (ReplayFast.packedGroup 6 0x5a40bf80590c5e0be4195879d0d9a48bc0c187250a1604cc13241258266031c1a2401d8076057400e844f026a05a200ec03b089e082401d80cd02ba03ec0c0802b003a03e422781690432056c00c8305052a4044092401d807609a4227815d110e06ac02c802b003a0b1209ac88706dd00ee01d810d958e2b64037cb0319ca2a7202bc6850ede36ba01dc02b007601bc02b8ab515762af48e585e30a5a2afc52b94ff10d61d1c54494ab069600cc1584057807601bc444810d0e8e015c2f192650c422224459843b0cf101be01d813500de2b046be8abe80df04d401d849f00de094c0a64135826a2af455d8ab50bc600ec02c802b151214b4a55886b0e46295c1ad8283008e53cc8b0816713ea2a7a09ac03b026a2c1c44392dc826b04d402b803b0bc60164015892d24ca52b467294ab14a60d6c14182ed0e02011c44394f322c20ec40b3cf2b07ce0c4c35f84350fbe0d0a09ac03b15a6221c086cc591515015e36e803b807618d402b806f821a2be202bc03b0c6a2be43228abb15ba2b3419a892d148600cc52f403b8076015c09a8ab5157a01bc55f413580ae00ec09a81670bc60a1c20581ad29710a1e3a382531da22c1a129c5e31b220ba20b3c16703130bb493241678f5e0ba209ac02b159e2b443828ec280af04d401d8057156a178c544874d12be00cc035414d99ca2a4a02bc13500760164201814d02be01ac3928056829b0164201926500562a2c1b48d35272628f43808056826b00ec31d8ac9026a499201dcaf90076043657d870505b500ee086840315f22b3455d862f00b200ac0a68283066a24b443593931486297c2ea8701007505362d58afd0e8e00745538a911c660da43a387b30f6a193c0c48d6a803b100ca17801d07ce31f40a390f0826f493465a833c821b1d1c09a814a80b3094c0b3805903020aac0a6935b026e043474c8302821b04340b381370e4205349ad80590056198c0e14137829a4d6c1558253026e3a3402c814d26b60aac0b48253050e04340b382d8826f0b4c0a6805926b60aac0c08169021a094c3178635080638cc229811b0672117409b4339a47604340b3901a823710d408d42d380b2053406780cd055603ec0ac818102d205fc086816704a600ac024814f04d215ec01c85b1055a12c407c912306e22c8c20683da829b01641558253029a0864412414d821a1a7415580590302059c129862f0c6a0e041ae888b0672114c169814c870301640c082530c6a05a40868167080a0b64229435d841222c2155c2ab04a6059c08680590f3a05643d280cf0d3a0ce40b4802b06ba0e0219cc88911160ce4229438180b2094c0b4836f98b2056a1aec0f902b21e94067818104d218d445588ad05b2114c0e1908500660372155c10d00b2094c0c0816902ce0d24156405982ce043402c89b10e0200ac390952080b3016415542d98cb20b4e22e84352476406a02cc10d02ce00ac02c872113620a0caa2405980b20b641698ab486733764088845d0cb10b6602c8671058352b4672835c855b459422e8435207a406a151c2a315a901663a3810d02ce094c01582ad0f061c845ff89b1113a29e438f81d7154e016491d42ad95fe2be43878abb00560b020ccd10109961894492410d821a0574129807905f1043608682b503322ad45618ec1157d066608682b5055a0b640cc82cf0e120ba66728a94833304340cc82b485b300ac15a8d3515aa292c0619264856b00ac55d83390581058e4448162855b0434155c0a306de311405182db033352b41fb410d85560434129907f08be0eea086c2b5005604341568199066a0b6493294ad06b60a0c380838123060bf216cca4300660b5c160cb65152106660158acd1a6a28f40198a5902be302a086c2b50556117c0b3825300562bfc1748aaf055a1d1ca7f88b3080618bc0cc843508ba019c61a810d19662402156c2ab05590ad615582b504a60f4c1cd845f0e8e0b642f182c087372aec169cac3166a2af2160cbd70e1e42041dd42b584a60f4c57f82a38bc600ac151886a855b1d1c12982d9091a0ab473282c0855b117c1cd82d3155d0aae0b382ad12660a0c155802b056a52442f180ef00660b5c9ae42b580562b3456a8ab5272634d438a8a3d00662962156c2ab02ce0ab420c82b4855b0aac78182b507ce0c4c156853f0912019c2019213285e210416f869f018d0ad6129802b056a524401980ee8557059c0158b2d055624cca4842ab965a059c01582ab292210661f3889e85571074781853f05550c0e91c830308ba30d2155c419165a00aca48806705560c4c8c0835b16a91076596802b083a324ca48441d965a00ac7819491055b0f9c156441984a62b4c5668ad51cca2b22111c0cf0d06088a208c747133e3202207cc2114b110068e08a7a84db011c136405388a614140f8871d00a50fee559850509da154454243f780562a2c1678b6487eb412406743df898242921edc5bd0ab213d422d849d1f750f6624d893e87a71d1c8498c80856b09bc11f94df02d2057415a80cc854f1a7418983e71d2e0a9c2c8828116e503964828559080e0392152c7b108b61fca0a6c7d30fa200440a682a508261d2491e42a79d2e0a9c2c890b505023ae2088c9af02210f160158b648753051c6db4323986a225c0a3832285bf53b4a7190f082031d1c16f40b7816e035c08043a7965a) (q (ReplayFast.packedGroup 6 0xf120a2c00f188a0da400080ef0e8e00cc0a68325028a178c57c818d1dd2081c3834145806605120a6c00f188a0da4077814d0bc62be41f18167872a00020a6c00f188a0516567892d14b104d6024800e82370f9c0368e96821b1a5c3e783570eba11248e3400f801e00ac43594ab03e2057a062c3570f2e0b22058c0590002021c2be802b0b3e168c24b80b501623bb4099836505ca1e5c2988333114902c618a833b22e9027e34a83e70626074c4208da7062a0e7402280b1013e462a02cc69500020f9c1898933108201647768513112a05e48ba853b0df101de34a8001010e0f9c1898c9303a621043cc8c35090a1afc2e38077013f0eb472e40598d2a0f9c1898c9310823bb461a87970a2607cc8c280cb06be061a007c00100b2008c007408f87ce00041898149010e1a745de807505ce12140ff406987ce0c4c0a484d716ba02148f38011177a01a44d7806c80df021c5de81d300ea359c242822080d30c4c1f38bbd071216440e083211b6d016602c8abd15f2053456740598002003c4678029000200ac02c8a89077a295c997837d0e0a2afa02cc001005621ac6c8815f06d20df454a4029a49a0f9c189841918fa4fc40b7839c801f003c55e8af905822b3a007d547001d00761e3854b0b75003e1518afe8003007403780290032228c0148001001e1a5c00e80590efa00ac01785d501de012405781050e5e023c36884a3181e178c57d940314be069c1d780c504da05cc0ba866a805f00643a64029803a01bc01480590002003c655815f00560e84aa2850480530004007869700b21df401480ef00920c9439791f5026a324c1eb83670da2055c14084a302de00ba014c0590002003c6558068801f080400e80590002003c014809f02d2060435d844e813f45c4100810d013e046ca7f8aba82370da435d8a90813f00ac0b3874c801f01bc00c802b001e0064444809f0e9a02bc62c8c44813f00ac31a864515762b345488add0902027a014c01d005201be0b481810692113a014c01d0052246c55994ff154d00a6086802906260164000877d1926007408d835b07f21224298881900dd046e0148001003a0b0c153806e813f2d946728af90e0a2bea037c8890402303c96e90c123960e92014c10d0002007401586350c8a2aec57c8a9115ba0da41538256803b000400e805900560804014806f013e03e400c8169089e114c1e581d70e6213b40ea8330813f0164000801d005201bc10086970efa00ac04f89010e62069c27686d1048a023c0fb84a3075e05140b8862f02364104563411b80b200043be801d005201bc0158201013e240439884ed034e09140fb86970da2128c04783af028a05c4317839f07f62a7204fca87153e2a846728aa680df1cbc282403b9bf6060a00ec06f089e080410c801d00523374229402980b200043be8029000201643be809f247636dc12281890076314c13f8255268900ee91d83c304f205b4452401d80de056c00e80f9060a006410080cd01f6113c0c0817f00020164015862f04d218fc320811b080600ec06786830312114c445817683131df404f923b02e20a7c13c84150bed00ee02c84810001007603782190402113c02c8001003a00ec229888b03120d6c0af806b034222cc08dc62f04d2100c08d41a1855a1df481e8f7b08ba019c179829103ea4d641a082af018e20f49a784151f4a09620c4c06f089e0164000803b08a6222c10c8201116601bc2278059000200ec229888b019a0074067868304a2056c10080fb030205fc015863f0c8205de41c87570de100a621a8413005225b41224171823611940b6c45d00cd01be0008059005601bc0b3c049090233a2057ca8b0bc62a42037c02b29220074037848f157901be00e82630dbe01bc6c8814c80df094c582403b8efa027c1f38c931db6117421a9332803b0164000877d0f7a1a740aa912d00aa1d742098133207a3dec22e8461089a04440bb8277053a09cc21683470022031ca1481710341000602c801d0f1a00ec0c0844f02ba01bc0fe80cf14320002037c03b02ba113c0c08001057e00ec0c080fb000218842be8059003a1e340158e0b012d000601d815b02ba113c443818102d2007402c82f919923164000814f0c5e01ba01dc0af00b200743c6803b01de01249a08105181e22242f18abb152205b46ac40af80764d040618059003a1e340778049020a02bc20885e302cd030e56985e315f902be02c801d0f1a00ec0778049020a00ac05785e315762a4457d8b65060e1c3452f40af80b200743c6803b01de0124082802b156a2b445458b65060e1c3452c403b80762bf40c48ad280df100c3c68719012e09040de8bbb015d00ee01d80c300de2b1a09ac83d1e220c6a061c02b292204d444380c3157e1ebc1dd801d00560c4c1f38b3910d5030e015813502ce00ec00e9265018652aa0b3cabb1522356c57d4135803a00ac09a9490815f1fb40e286950f1a119c14f845d086a02bc1d78292826b01643c6835700d300ac302403b956a00ac8a78a8a803b00ec0c0801d02ba113c31a8201043201a200ec03b089e057400e935b00020a5c227401d80b20074024840304d5007601d815d00b2007409a80f91052113c10c806901f615ec0a7857902d218bc0da813b01f504d601d801d02ba113c0b4813502b608642bc80fb0af6053c414844f0302) (ReplayFast.packedGroup 6 0x6c0068001002a012407780230baa021c1f383130292135c5ae808523ce07740088db717b212f400b816f1d7e34949e780bd09dd006e0068001002a012407780230baa01a43e7869d098200cc1ef841f04fa112475f8d2523fa13c408980f4802b003c000808701f615f4015815d0356223400a821f058a003c067815d0012033400685d502d2000404383e7062603bc024816700be05643cf8f0d0306011c1c592e5068241bc06581eb073a054ca144015801e056c0068169000203bc00a804903021304019815f00361f1475981090921006e0c1845307fe057400480cd02fe0564137805705c623641e68160802b00340138048801b003c0b4815b0036114c12883ff0062033c006815f1dba060a006c00f0002016400a808701f60604310857d005607e4705800c80b3003c01880cf043e0004043801b08a6224412880fb0afa00ac022ceef02b900c600a800100621e0c0864031801e000400a808701f6060431080b10061006e007815b002a000401883e706260164067801b0f0601b4658401b801e0004018804f02b2057400d93b30305006e0008087001e03ec00a81810c4215f401581f91212369a00ac001010e003c07d80cd0afa00ac00d821f019e1a0c18b801b0002011401180a3001e056406680cf0d060604018802b07ce0c4c0a484d716ba02148f388cb00220ff4031822500e617b404981dd00da0a6400a4073830605a489480dc80c70004022831307ce052401884d716ba02148f38011001e021c07d81810c4205a403f80dd0352221425e80630b22138410185670ad219fa031c3e71b6e07ac18e4045801e033400d80cf0d06087c000808701f615f4015815d111a0b1400780010036033c066800902ba00c40b4804f02b21e7c786818300fe0112027c8cf0b39011618983e7008a210402f804f1712446411d807c809f479c027405faa5e2e8a027c88500221a9c25e80f10ba501161f3859103d6369c71d81790a81006e0078001010e03ec0c08621006215f402280690f9e1a74229889100be13041ef841f089213ec8fe80630036013c428401b9c464b1c00d847880bf1a743e784c11a910116018800100be003c0ae815b0002021c07d81810c420334018857d02d205fc0ac802708a601140c188d92022015c1e683cf032201ae319827080af44c4229404582b605a422983ff04a2021c310803301ba384c019806b06be1304317812101aa011408b8bf7040e0d42022d27d11962e9c2154027898200041f38313004e01142f680571712109c88c87db13f2462c2c884492539015e2f6831307ce130404391e703ba174435080ed24fa1bfc2248d271db6369c0b58016808b0c4c0c38196804f0c4c26080330e560d7c26488410d3e009c2e9822f1711009e04a9429004e1afa018c00f029e000404380fb0afa05a40ad818104d2277406e8031008a014c0008087001e06e4018804508a62244128802b02ba015c037c0cf0d16024202bc00f02ba0004043814f037200c402284531122060407d86210afa056c0b4826913ba0374015836302b203140af8183199a1a443498ee91ad615340964045801e0604000808701f615f40ad814f02d209a44ee80dd07ce0c4c0b387fd02b2057c0c182e3008a1e0c064810d03aa033c107831f0465011600781810002021c07d857d02b6053c13489dd01ba0f9c18987fd0306059c0ac815d038e003c0c08001010e03ec2be815b029e09a44ee80dd062601dcac2809f090a032c053811f091100c6007814f03720604000808701f6056c0b4826902fe00ac0668045030600c4011815904de015c0678683042e01bc067862102fe1a040398773032101ce0678681029e085c3418f0d0f4e088c614807303b21aca037c311061e04a42ec87730331015e0078169008a0004018815f010e03ec0a7826902b600ac3e7805708a6094444883ff0f55015e000800f0302021c07d857d02b6053c13489dd01ba0f9c1898cef011e05242428da700de12ec0634031801e000404380fb037215f4015815d035622341628001010e003c0ae888d001201140c1814f037203340c080fb0c4215f40ad816904d2277406e817f0056059c0ac826f1ce2038c88083c700ae00c2094c311061e176435981e10331011600780cd029e0604000808701f615f40ad826913ba03740158045019e1a0c03f812588a62244666407f801e000404380fb030218842be802b07ce0c4c48492e4808b003c0a781810002021c07d857d02b609a44ee80dd008e0e2c3959161008a1f3c34e807506ee1bdc6a4807f09760494a00808f045649843ae853308f10116007814f0302000404380fb0afa056c13489dd01ba011c1c5872b22c200ac0ae81ab111a01146668452808b0e2c1f3831303a64b941a080c7008a081472e918a801f003c2ea8135025203bc05781f101b605140a685e30ea905360158ad1280629620a2c00f01de07c401581670256178c2dc412b80562b4452c8b2515a9036e0f883bf0e3a129c47c903d01b504a609a800f0baa1d1c00080ef188a02bc1b4814502da0c940a685e31ad63ba457c80d5040e48240c6873d0716011c467825d025204ac19f8c60829b003c62280ef0baa00040158ad1029a500c4678a59249a32d41c580470dd6019c29d824682db04d400780af028a3114077802b02ce028c5b2414d8146)))) (q (q (ReplayFast.packedGroup 6 0x1240578015002e0ad42f182cf1459005602480ef0baa005434a84c10e3a0ae437d87d91b3a0e344b14015801e178c32f400f80562f1c57f40078002000c02480ef0baa002c34a84c10536041438e82b90df620fc61a87d91b3a0fac4264003801600040068013010e003c00180231ce637cc0ae817b02b6223418284891dee0e3c02780cf0d16082a001c00f02b2000404380fb02d205fc006801302b6006418280270c420054003800308a60f2c1ff912b19f235ac19783a3088a15342dd855905c2243c0cc86310131000e00a800700161a5c3c18001001a004c043800f01f6056c18281690032009c310896b02b205fc015817d000644ac05f80bb01ba152c2a6801b00a20a34170844b088a068c1fe84070b76243c00e85ab002e2e2407380cf250e231c46590050022083c07689a9030604fc194401d810e056c2be817f029e09a481b90070956007406783ed03b638fa00ec6970f9e1c746a484c48037003c0b48001010e03ec310854d0a961d0c0068013060a25ac0bf800b0d5200742d580170036033c27a82150a4616ec91d890f0076039c1099004800700540038027001a0064007815b00060562003c21f002e06e2001c00f02d2000404380fb0c4215342a5800d00260f543a1830512d605fc00586a9007e000c003801d0b56005c01880cf0ada11ac33f8439222500fe00781690002021c07d8621001a004c1ea83c90c9600ee00781690002021c07d86210a9a152c00587830e860034009830512d61aa400e801700da033c269821508ee012a00ec6210a9a152c2be817f029e09a44ee8e67206e06640c880e50ada0acc15e821506a613d429c87f3041a254438b4015800200340098087001e03ec0ad830502d20064013862102b205fc00a845307960ffc8958cf9017603741979131074611142a681830b761564170890f033209a431880e71afe00cc10f4015801e0574000800d0026021c07d857d02b60c140b48019004e18844b5815902fe002c01583a1002a209c10f81b9007644ac05f80bb01ba152c2a6801d05c21114203834f047a16ec48f803f0a02179c0ed8267037d00fe4468184803b00740dd82fc807700ac0008087001a004c005800f02d203ec00c80270a9605a40ac80870c4215341ea815b0742005443081b9043e0024182896b02fe00740dd8eed06360eb472e80310ada19fc33a84410c5e31443fb403180060c1427a844b122e08f42de81a901ce08441a8401d82ba15f4182862112d605fc018841b003a1264446853d124604e42fe40318c42192a00ec15d001205fc2f3804b0a1a0b743d1856d0fed00560ae888d060a18840bf8015225602fc05d801d0d221a4c2f385f11242152c2a6809b003616ac3108c9f029d0076182857d22b6057200ac62102fe0f5401886910d2600ec2d5854b0a9a0054325801c80770c144b5817f029e152c182857d0ed215b481b4031911a15f47014027801e060200ec5f10037245c2de80e70cdd005e00580010f9e0ae200ac1a9016e041c2f385f10b7601ac2b5867c8017000400680870056005407d857d001603bc02480170046013c0ae81ab1b8a006c10f915a803706d441d92a8802f060407d804901de17540668169002600ac0ac80170146033c009815b0032087c182896b06e20c1434080870c4205fc00d863907b618cc3d387f10cf631e43fc8009087a12ac1aa80d504fa1b5c2e8401b860a188431b81a50812355c33d83550fde037c3cd401782b21794066816903ce00cc260815b030609bc0f182e3046608e46ab8207041a010c6b388f1001215642b58de88017005406680fb0002003400980870056002c00b802302ba2234067857d0d06056c10f8e02802f0054066800b0002021c0c08169001a004c0ac80cf01f618840bf802b02b60064182868112d6152c2a6837107b5002e0068019000200540068013002e000400a8023252a0ff40d587c5119e0e0c0058eb301f603340b4800d0026056c182801b009e114c1be83cb0075006e0ad8305051606e42b08353035e21a200bc159010e060407d862102d200ac0ad830512d6005c380826f0036063c01984c901ba04ec317803e803715f40c0862102b6053c0dc8269224e40dc2d980dd0ad212ac0238d6509e5005e0ad818102b2021c07d86210a9a152c36d80cd1152005c00d87430f9e00742b6877120a21fec15b87ba803b05fc22581a901ba0f7c0198360803715f40bf800902ba40441e387b1089615640d481df01ba00cc0c1401782b60c140c08159010e03ec310854d0a961b6c066817f1152053c0dc8269224e40dc73390070ada0384255801b0e86359c00b8207054a0394889401b81f618840ac854d019a00240ae81d107b2007200ac00d0506000400a80232b4e02bc00d85e3031a2be200dcc45004600ac1ac8b64802f0af43dd40158002021c00a80170afa098a00bc001001a004c00780af060a021c061888d002a4c143a383dc802b003414180010026003c0778049188a02bc01980150bc62be452f818d076a013c1e58324802b01240778033000200340098acf18722962007d5a7001b00040078169001a00540778049002e1e0c34b811b00a5005e007800d002a03bc02485d501b6033c0f8818302b6083c10f816913da114c0b3828e802b003c0668001010e03ec2be802b0036087c0678683062e) (ReplayFast.packedGroup 6 0x113c1048033001e113c00f807902ba002407c8159000200fc39b80410722066c1bf8067036200f2020c00f02b6113c0ac81ed001e060422780fb01ba11640ac90dd00c900fe00780fb02b6113c0ae888700f2000438f869506be034428386d50da61e641424033801e113c104800f02b20334227801f00f2057407d93db0356221c00485ab01f205fc00c815b0066033c70185810afe1482019c00f01f6113c0c0815900661cac1af80dd0b2202fc22c90dd01de130416680d5012a0a7c44780410205007e01f800f003e113c0c08159040200ac0e1806b111218d402982ea807f003c00f8183019a113c0ac815b0076003c227801f27b608040e180fb00020f840c08075111218d42be862101ee17b4260803f0fa20ee418c80ed1e8616442e7403f8d3a0f7c224911b0ec500ee72480ce803f003c100815b003e003c0ac844f019e060468180152092114a00fc00f01f200cc00780fb0302037422c803a801f00fc000800f005e0e5c1f88d9511a2021c244806102ea19441ad801f005e000400788d11b2a0e5c043848902f20fc45f7814104b6144c03488410dce011a034c83d0d8a4fc2023c001001e23440a0802f072e021c4208133097212541f2855f08f500fe000800f005e0e5c6ca808709120004007802f1b2a23445f783850726108c212801108420fc41fc8179107a4b3ca8e8f031422135c461402f801e004c015802f05761144000800f11a20504009802f057600fc023821d0056021c016806924ca01f2034ca9115f6439c5668afd0afa3bc2017c02f00d100b600088d11b8a1084016402f801e011c0178001043a17540778391016602247a2406980320b0a031c5e317d1017e00080a122aa234404387cf0d3a0e0c09e8d6d0021013600088d10e56050a023c03f01460064026403f8032003c0098001000a0e9a007c00f163e00ac9a0803f01b229aa01fc03f000201cc0078019114500fe0078b030f0a2c7a01dc69d00761cac260842f10e1003e01f8069001d010e00083870d1a1e5c21a81b2801f00ac00c806300561d1c02f8901008e003c01f804300da520c1db8077211d01b6038805f001e00fc021830300da22540178049015e178c082812a80ef100c14d406d80561d1c02f80470032003c02181b300da302c532407180be006401582d72725017e023800f007e010c000807106fe0cf402f83b70c5e18ec03b84030bda11942338f391d7e065408782ca80ef2a3457186231545017e0008071003200ac02f4071803200fc015874716b6052c0198afa80db0c0c6ea85ad0c5e0ff40384047803200ac023806380c62bfa023c043001e01ac00c802b007e1d1c023890109c901ae3c18001001a0cf421a8076808f1a5c000837f0e6e01b2007c00f15fe2b542f1802e801f00ac0078019008e1d342f18c0b14b1014e34b87830e3a2cac5c684ed0fa2129c25189e508f21d82023c0190056014c007c047007e1d1c00c800f02c600ac035400f8032011c444803f1df20404019800e808f010c34b8783000200fc015801906fe1cdc02381a70da20c04251880508a1021634b80010e6e13b40fb806d867a01b2029cc0b14bd00fe0298fe1007d01fe00083f11266009c18984570782538c0a393af186a0cf40d9407d82562a2a03bc697039610a42454075801a117402c405380860004029807387e2042a038c895064501b6045866a80cb100c032806d03ee0cf2036c40300020f84181873700ca225419e81a705e24e1c11380c108ae53d2032c00107c2119419388a480a7006401f404f9a5e031c0ff86a300ca1d84244841480870004021803700da010c000803700a62a4c0278aa900861d1c9ed801912022d6c582803325ea27d2027c043000200dc027806d8086006411f8b0910862614051806b80661142031ce6115a9013e0008043006e013c029806b0032018a035c04300d300dc000406395f200049ed805f9cc2090a02cc9af00021a740d98155086a072c033405780020f8417740538002010c5ab803700310146201869d108204cc0a88415098e0d942738070809f09bc81c404b80020f8418982ad001a117421a806704f23de476d84571ca9010e077802b00862a646518a4a808703bc01585f2803b007401d87d3082d00fe077874c8077100c1af869d024e01d404a91b3082a0a7a018c72b1c3d009e00083f10626329404e8cf6803b00041c283f10d3a0934079805508ba04cca2281108037100c20a80178756125200ac015001b00041f0800d1f620ea4122401580020f8422e8435135e019c13c82f12986097a006c00107c222947d88123082a10a43a8831b0632459a005c3b70c6a1802003c59b1811000e00c93db245900060058001000e39cc6f9817b0006003404380490912013c77b40078006002c000800d0026021c00a816902b603bc024800708a6006c3c18697002e033c4f681830e6e13b40d386d128ae16440e484a7012611e200dc15b010e03ec182857d0056057400d80cf043e03f200dc04901de175434a81fd09820efc14d82fd0e3a0ae437d86cf107e3f5c3ec838d12cd001e0018001009203bc00685d50016004c043800700361e0c34b817d17120bfc0ee832d00da397400883e907d645a407681571b3613441d985d08037087c067815b060a03ec2be802b01fa057200ac00d0032000c00580010026)) (q (ReplayFast.packedGroup 6 0xc14001888d006602e41548ef117ba0fcc067853b0e3a00c2019c087111a000400380f902b60c14001803f0f1a09ec037402d80020f8418580b8802b006400380030002113c016818b003e05640a780150072014c067402d800e00ac001802d038500be020815c805b001c0ae844f0032008c01980070032009400381810032113c0ae802302b23dac201800305110096001819f0047000446e878d0045006600380fb005603e4001815b0002033400c808711a215f4012805f02820c24067814f1d1e114a012c007019a03e40ad83050006060c000815d21a205641858df708a5006600380cd01f600ac07c81810006060c0ad8001089e004c0c5801f02b2053c13481c3227e037400c805700b200ea00cc57b060a1884325803d1ee1004e003844f01f600ac07c815b000605740d58013058e009a009c15d030603348688158800f000401788dd000e1e340118003002603bc02484b7007e041401240138056000401788dd000e1e3401180030032004c8c34019805600bc00380010f1a0064001802d043a39cc5ee83f30a760bd4018c6d1015a1b62016c02d006200ac0178007000223743c68023004e000c0128097092e353456c402d805600b2018c02b005e001c00088dd0f1a008c01380190006297c5488aa7087e2bec38c869504622c0c1cc82070df6130425587e115b900760188b0c800f4f6c0178019000600040038b2d003a00848aa80a1252a1f14212828b0ac20bd40e64021a45621b200ec01d0032000c0108007165a00d200ec007165a0064001801c800f00640018007008a178c2078ace808b001c017803f0032000c01a802185a22a140318ad8800f00bc01f93db0002237400c800315f2297c5488a79159a0c140038afd0efa3cc4010400783c61c4c342800717d10106067868b03d1009615d8847004a29ac58a9341087d009642387b914aa0c94555870d1959008e798800080430aec0108b0d14d64d044c440218f722aa452a83250a59007657c898914bd0056007800300d600ac0e14011a1a20572001c0030372000400a80110f1a1cc446e823480230074000801511ba000c023801115d22b7453a8087159211640208a3e802300540228001004a004c0018023165a00649ed858305ee2374114873d18fe33ec5ee804d00ba00848aa80a120b2004202ec4a915f100869168d4f00422b42026c00111ba0102012c00300462cb400a801d008a160c00088dd16060204020955c80474f6c00a801d008a008c2c180030002113c134815d01f2056c44683050092016c09880248047000446e8003066e008c3be8ad9150a2c0c31080eb208d011600e8001002a23740018087026e02949818019150a2b645c78a9d060a113c00a80010d5a02fc6a78a4f162a04c4074401d803a00540018b2d008e00d69ed802d8032315a00ec001002a062c0d5802d019e056c001814f01f6005400088dd04d200743ce86650262449c06e401d800609a400a80010316057444388dd003900b600180150002062c0ae888711ba1ebc134801d839e00a400e401580060004007814f002a00d42278087043a0aa4030802b0172160c0168bdd07c214c429d8453033a09244488045019d00d6007804d001e03ec00a8003029e00043c1818104d200d4067871f033a069c0ad8083224e03541bc80dc806b0054001800f029e056401c80848067003c02e814e802b003c0668033019e1a0c001814f02b600540ae8035089e021c2c1888d00c203e4182837280c3003c00083f1017100d60078033019e00540ae800303250076015815b003a03e200ac00f02b6033401980cf0d06000c0a78001002a113c04383090b0600ac09240159152003c01980cf0006053c0ac8269007200541274033801e00cc0ae81ab006901360ae8181000601340a74035801e000c0a78001005603ec2bd805d089e021c01a8013111a0d3202ec181009b39940ac4033809a003c227815b000609a40c080cd029e000401580fb009215ec04191270b66038406e80ab01f20c14019803d801e05fc44486211072222423f85f880670054130401d910e053c1828dbd01f5000e001820100060004002821e8007000400e88dd007e011c001878d0e6226c4075803d0065011e00088dd07e2318460e40038002007446e8003008304c40754003807a007401f80ef0006113c5428b0d149e010458a4003803a00fc01e804700661e5400082f70e7a237463f8bdd00060cf4450403380020bdc39e88dd18fe2f74046877b114e034c16a94b6800703bc01e93db0066000c5678ad10e0a32b2001c03d0afa4f6c1148019000610040108af908b22912010c70515f62a540108a46808f000417b873d11ba31fc42a404186f6353a01fc05d000100f600e872500020bdc46e835f098231fc2c88bdd007a387440b8ba70ae6004201ecd0120b20b32019c0f901f60dac0c04021817e287431286270b4a389c0f286ed0042035c081403195f22a4c22a8aa8804f000446e82fb0f2a31f419e8d06803b003c0008033070a00741f880b902b2113c055802708a604740ae401d801e000401983f1017206042278159003a033c6818015089e114c06787a504350076007800100660fc405c8181089e02ac00e8031111218d466a4033801e00040198005019e23440a0815d010e223434580f902b60c1413a4033801e) (q (ReplayFast.packedGroup 5 0x24008844f00161e0c335800300d60cf422981fb019204cc84f80548007001c0048011001e113c0c0815b0c6a08b4007802b01f6056c0c080070012004422780010016062c31a857d07e219ac30f86970f060c4c06481d503e607ec00180ef00920e1c7ff80a90b2214c429d80168007000c0c180010b3e168c33c8497016a2e341258cf7019e0d6c1c3820f01ba03fc11b400b801e001c0048011089e056c0ae800d08a6002c013862302b1004600083f11ce60182005c00f001a113c005800f001a09440178009000e000c3c687ed012e07cc24b811909250036007815d001203ec0c080071266008c016844f001a04bc008804300fd0046443862109410036189800107e2311c1ce84571949002600780fb0302056c0158001000e0fc40668009031602e4227800d04a2114c4458455002613ac067801104d20052008c40300210056003800f001200040c583f101720034127401380020fc40c580b9089e05640ad85790af6053c1fa8011855a000c000869d00a20f441c38841112a04cc0a8801b00aa139c274807b077100360048007000600041898011055a00340258895067a11741c390e103de013c67b4011800e003c000800901f6060401580030c4215f400880b50b4603bc1e883ef21c226bc2448853009d004600083f1031602e42278635111203ec31081b702c9002600780fb000e000c0008009010e01845f7803f0afa31f4134804907de016a004c00f0356057400480cd02b6001c227801102b207b4001826f005600041f883130d6607548708341068e538c6238457095a0b7c20c4011910e003c07d802b000e009c009857d0589003e000800707e2000c0078027002222a45f7803f1ce631f45968b8f07de3f8400a801914be296c7008a328033000c003800f004e00040098011007e0fc47398bef18fa0fbc7f08015165a00ac1ba8115061a008494a83fd077a4d9a00acb2d14a6262454940118002003c0038d610002001c00a800f0026009c001801114be29ac529845514a90046008836d1312007200ac03701dd004e000833711ba00a2008ca9115262d645454007800e03e40ad8305000200ac07d80150092004404388d1000a0504016857d019e057422f8ef0802300540248007000200640038011002a0124077802b0006004c0e1801f08060a6c012401f82b2113c0ae8f6b0301004e0088015000e03e40ad83050f1a009c0fe802e80230054024800701f2000c0c18001019a004c468803f028200440ac4013802a01240038001002600660c5801e802b001c0008019002a00b401882a102b900c600380fb002a021c2be80190002087401580f902b6) (ReplayFast.packedGroup 1 0x3043e001c00180050001001e1008002800b00140dc40038002001c1f8800f02b6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176658 : (runProg 6 (evenMask 217) (s2176658,get4 s2176658 0) p2176658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h64 h91 h100 h106 h112 h122 h123 h125 h126 h181
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3538 u208 208)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2176658 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2888,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R Z3986 u91 91),Z895,Z895⟩,Z1536,Z2303⟩,⟨⟨(R u71 Z313 71),(R (R Z3102 u122 122) u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z4059,Z1048,Z1048⟩,(R Z1661 u161 161),Z2488⟩,⟨⟨(R Z550 u140 140),Z3376,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1215,(R Z4144 u112 112),Z1215,Z1215⟩,Z1869,Z2647⟩,⟨⟨(R u7 Z691 7),Z3912,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1394,(R u57 Z2074 57),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2917 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z945 u91 91),Z4004,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1564,Z2330⟩,⟨⟨(R u65 Z396 65),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),(R Z4079 u106 106),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1720 100),(R u121 Z2529 121)⟩,⟨⟨Z569,Z3445,Z569,Z569⟩,⟨Z1275,Z4166,Z1275,Z1275⟩,(R Z1903 u69 69),Z2678⟩,⟨⟨Z735,Z3930,Z735,Z735⟩,Z1428,(R Z2139 u170 170),Z2808⟩⟩,⟨⟨⟨Z141,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z141,Z141⟩,⟨Z981,Z4023,Z981,Z981⟩,Z1601,Z2392⟩,⟨⟨Z440,Z3257,Z440,Z440⟩,⟨(R Z1132 u151 151),Z4097,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R u100 Z1780 100),Z2571⟩,⟨⟨Z610,Z3651,Z610,Z610⟩,(R Z1317 u122 122),Z1952,Z2695⟩,⟨⟨(R u65 Z821 65),(R Z3950 u91 91),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1477 u125 125),Z2201,Z2835⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3015 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z4041,Z1003,Z1003⟩,Z1626,(R Z2429 u112 112)⟩,⟨⟨Z490,(R Z3315 u112 112),Z490,Z490⟩,⟨Z1178,Z4126,Z1178,Z1178⟩,(R u100 Z1836 100),(R Z2616 u179 179)⟩,⟨⟨(R u6 Z647 6),Z3867,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1378,(R u71 Z2002 71),(R Z2751 u125 125)⟩,⟨⟨Z858,Z3968,Z858,Z858⟩,(R u126 Z1511 126),Z2233,Z2855⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,Z3990,Z900,Z900⟩,Z1540,Z2309⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z3117 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1055 u69 69),(R Z4064 u91 91),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1676 65),(R u57 Z2497 57)⟩,⟨⟨Z554,Z3384,Z554,Z554⟩,⟨(R u57 Z1225 57),Z4149,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1880,Z2652⟩,⟨⟨(R u7 Z704 7),(R Z3918 u106 106),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1414,(R u57 Z2081 57),(R u126 Z2787 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2921 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z4008,Z951,Z951⟩,Z1576,(R u126 Z2363 126)⟩,⟨⟨(R u65 Z405 65),Z3211,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4083,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1744 u106 106),Z2541⟩,⟨⟨Z577,Z3488,Z577,Z577⟩,(R Z1293 u154 154),(R u6 Z1924 6),Z2682⟩,⟨⟨Z758,Z3934,Z758,Z758⟩,(R Z1454 u157 157),(R Z2143 u170 170),Z2813⟩⟩,⟨⟨⟨Z188,(R u57 Z2954 57),Z188,Z188⟩,⟨Z986,Z4027,Z986,Z986⟩,(R (R Z1612 u64 64) u160 160),Z2398⟩,⟨⟨Z453,(R Z3262 u123 123),Z453,Z453⟩,⟨(R u71 Z1146 71),(R Z4113 u106 106),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,Z2579⟩,⟨⟨Z618,Z3692,Z618,Z618⟩,(R Z1321 u122 122),(R u7 Z1968 7),Z2729⟩,⟨⟨(R u65 Z830 65),Z3954,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1481,Z2214,Z2839⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3074 u64 64) u188 188),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z4045,Z1013,Z1013⟩,Z1633,(R Z2433 u112 112)⟩,⟨⟨Z501,Z3320,Z501,Z501⟩,⟨Z1193,Z4131,Z1193,Z1193⟩,(R u100 Z1841 100),Z2624⟩,⟨⟨(R u70 Z661 70),Z3900,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1382,Z2011,Z2756⟩,⟨⟨Z872,Z3972,Z872,Z872⟩,(R u126 Z1516 126),Z2242,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2907,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,Z3996,Z909,Z909⟩,Z1547,Z2317⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3124 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),(R (R Z4069 u91 91) u112 112),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1684 65),(R u57 Z2505 57)⟩,⟨⟨Z560,Z3390,Z560,Z560⟩,⟨(R u57 Z1232 57),Z4154,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1886,Z2660⟩,⟨⟨(R u71 Z720 71),Z3922,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1418,(R u121 Z2106 121),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2925 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z972 u148 148),Z4014,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1584,Z2383⟩,⟨⟨(R u65 Z412 65),(R (R Z3233 u64 64) u191 191),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z4087,Z1110,Z1110⟩,Z1763,(R Z2562 u178 178)⟩,⟨⟨Z587,Z3611,Z587,Z587⟩,Z1297,(R u70 Z1940 70),Z2686⟩,⟨⟨Z777,Z3942,Z777,Z777⟩,Z1459,Z2188,Z2819⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3001 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,Z4032,Z992,Z992⟩,Z1616,Z2406⟩,⟨⟨(R Z472 u106 106),(R u126 Z3294 126),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1153 71),(R Z4117 u106 106),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1828 100),(R Z2588 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3794,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1343 u155 155),(R u7 Z1978 7),Z2736⟩,⟨⟨(R u65 Z837 65),Z3960,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1486,(R Z2221 u123 123),Z2844⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3078 u64 64) u188 188),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z4050,Z1032,Z1032⟩,Z1637,Z2444⟩,⟨⟨(R Z521 u91 91),Z3351,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1200,Z4135,Z1200,Z1200⟩,(R u100 Z1847 100),Z2636⟩,⟨⟨(R u70 Z670 70),Z3904,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,(R u100 Z2038 100),Z2765⟩,⟨⟨Z878,Z3978,Z878,Z878⟩,(R u126 Z1520 126),(R u100 Z2269 100),(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2911,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,(R Z4000 u112 112),Z925,Z925⟩,Z1553,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z370 1),(R u126 Z3200 126),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),(R Z4073 u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1698,(R u121 Z2522 121)⟩,⟨⟨Z565,Z3425,Z565,Z565⟩,⟨(R u121 Z1260 121),Z4159,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1895,Z2674⟩,⟨⟨(R u71 Z727 71),Z3926,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1422 u91 91),Z2121,(R u126 Z2797 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u57 Z2929 57) u185 185),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z977 u148 148),Z4018,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1590,Z2387⟩,⟨⟨Z425,(R Z3237 u191 191),Z425,Z425⟩,⟨(R u7 Z1126 7),Z4093,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1774 100),(R Z2566 u178 178)⟩,⟨⟨(R Z601 u5 5),Z3641,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1306,(R u70 Z1947 70),(R u100 Z2690 100)⟩,⟨⟨(R Z791 u112 112),Z3946,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1466,(R Z2195 u171 171),Z2824⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3011 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,(R Z4037 u106 106),Z999,Z999⟩,Z1621,Z2422⟩,⟨⟨Z478,(R u126 Z3301 126),Z478,Z478⟩,⟨Z1163,(R Z4122 u106 106),Z1163,Z1163⟩,(R u100 Z1832 100),(R Z2593 u122 122)⟩,⟨⟨Z633,Z3823,Z633,Z633⟩,(R Z1347 u155 155),(R u71 Z1994 71),Z2745⟩,⟨⟨Z849,(R Z3964 u112 112),Z849,Z849⟩,(R Z1505 u62 62),Z2226,Z2849⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3098,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,(R Z4055 u112 112),Z1039,Z1039⟩,(R u1 Z1644 1),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z527,Z3359,Z527,Z527⟩,⟨Z1210,(R Z4140 u112 112),Z1210,Z1210⟩,(R u100 Z1851 100),Z2643⟩,⟨⟨(R u70 Z677 70),Z3908,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1390,Z2064,(R Z2779 u62 62)⟩,⟨⟨Z886,Z3982,Z886,Z886⟩,(R u126 Z1526 126),(R Z2297 u173 173),(R (R Z2884 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2889,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z3987,Z896,Z896⟩,Z1537,Z2304⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3103 u123 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z4060,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),(R u57 Z2490 57)⟩,⟨⟨(R Z551 u140 140),Z3378,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1216,(R Z4146 u112 112),Z1216,Z1216⟩,(R Z1875 u5 5),Z2648⟩,⟨⟨(R u7 Z695 7),Z3913,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1395,(R u57 Z2076 57),(R u126 Z2784 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2918 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z948 u91 91),Z4005,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1569,Z2334⟩,⟨⟨(R u65 Z399 65),(R u126 (R Z3208 u125 125) 126),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z4080,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1722 100),(R u121 Z2531 121)⟩,⟨⟨Z574,Z3446,Z574,Z574⟩,(R Z1290 u154 154),Z1905,(R u100 Z2679 100)⟩,⟨⟨Z739,Z3931,Z739,Z739⟩,(R Z1449 u157 157),(R Z2140 u170 170),Z2810⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u57 Z2948 57),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z982,(R Z4024 u112 112),Z982,Z982⟩,(R Z1608 u160 160),Z2393⟩,⟨⟨Z442,(R (R Z3258 u123 123) u125 125),Z442,Z442⟩,⟨(R u71 Z1139 71),Z4098,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,Z2573⟩,⟨⟨Z612,Z3661,Z612,Z612⟩,(R Z1318 u122 122),Z1958,Z2700⟩,⟨⟨(R u65 Z824 65),Z3951,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1478 u125 125),Z2203,Z2836⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3052,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z4042,Z1004,Z1004⟩,Z1628,(R Z2430 u112 112)⟩,⟨⟨Z493,Z3317,Z493,Z493⟩,⟨Z1181,Z4127,Z1181,Z1181⟩,(R u100 Z1837 100),(R Z2618 u179 179)⟩,⟨⟨(R u6 Z648 6),Z3868,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1379,(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨Z860,Z3969,Z860,Z860⟩,Z1512,Z2235,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2899,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,(R Z3993 u106 106),Z902,Z902⟩,Z1541,Z2311⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z3118 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1056 u69 69),(R (R Z4066 u91 91) u106 106),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),(R u57 Z2499 57)⟩,⟨⟨Z555,Z3385,Z555,Z555⟩,⟨(R u57 Z1226 57),Z4150,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1881,Z2654⟩,⟨⟨(R u7 Z706 7),Z3919,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1415,(R u57 Z2083 57),(R u126 Z2788 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2922 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z4009,Z952,Z952⟩,(R Z1581 u91 91),(R u126 Z2365 126)⟩,⟨⟨(R u65 Z408 65),Z3228,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1102 70),Z4084,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,Z2553⟩,⟨⟨Z578,Z3500,Z578,Z578⟩,(R Z1294 u154 154),(R u6 Z1925 6),(R u100 Z2683 100)⟩,⟨⟨Z760,Z3937,Z760,Z760⟩,Z1455,Z2170,Z2814⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2955 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z988,Z4028,Z988,Z988⟩,(R (R Z1613 u64 64) u160 160),Z2399⟩,⟨⟨Z459,(R (R Z3263 u123 123) u125 125),Z459,Z459⟩,⟨(R u71 Z1148 71),(R Z4114 u106 106),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1798,Z2580⟩,⟨⟨Z619,Z3750,Z619,Z619⟩,Z1328,(R u7 Z1971 7),Z2730⟩,⟨⟨(R u65 Z832 65),(R Z3957 u106 106),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1482,(R Z2217 u123 123),Z2840⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3075 u64 64) u188 188),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1019,Z4047,Z1019,Z1019⟩,Z1634,Z2436⟩,⟨⟨Z504,Z3321,Z504,Z504⟩,⟨Z1194,(R Z4132 u112 112),Z1194,Z1194⟩,(R u100 Z1842 100),Z2626⟩,⟨⟨(R u70 Z664 70),Z3901,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,Z2019,Z2757⟩,⟨⟨Z873,Z3973,Z873,Z873⟩,(R u126 Z1517 126),(R u100 Z2257 100),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2908,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z3997,Z913,Z913⟩,Z1549,Z2320⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3129 u62 62),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4070 u91 91),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1685 65),(R u57 Z2506 57)⟩,⟨⟨Z561,Z3412,Z561,Z561⟩,⟨(R u121 Z1249 121),Z4155,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1889,Z2662⟩,⟨⟨(R u71 Z721 71),(R Z3923 u112 112),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1419,(R u121 Z2107 121),(R u126 Z2793 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z973 u148 148),Z4015,(R Z973 u148 148),(R Z973 u148 148)⟩,(R Z1585 u91 91),Z2384⟩,⟨⟨Z417,(R (R Z3234 u64 64) u191 191),Z417,Z417⟩,⟨(R u7 Z1116 7),Z4089,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1768 u36 36),(R Z2563 u178 178)⟩,⟨⟨Z590,Z3613,Z590,Z590⟩,Z1300,(R u70 Z1941 70),(R u100 Z2687 100)⟩,⟨⟨(R Z787 u112 112),Z3943,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1460,(R Z2191 u171 171),Z2820⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3002 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z994,(R Z4033 u91 91),Z994,Z994⟩,Z1617,Z2419⟩,⟨⟨(R Z473 u106 106),Z3295,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1155 71),(R Z4118 u106 106),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1829 100),(R Z2589 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3810,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1344 u155 155),(R u71 Z1988 71),Z2738⟩,⟨⟨Z840,Z3961,Z840,Z840⟩,Z1487,(R Z2222 u123 123),Z2845⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3095,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,(R Z4052 u106 106),Z1034,Z1034⟩,Z1638,Z2453⟩,⟨⟨(R Z524 u91 91),Z3352,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1202,Z4136,Z1202,Z1202⟩,(R u100 Z1848 100),Z2639⟩,⟨⟨(R u70 Z673 70),Z3905,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1387,(R u100 Z2043 100),Z2766⟩,⟨⟨Z880,Z3979,Z880,Z880⟩,(R u126 Z1522 126),(R (R Z2272 u106 106) u112 112),(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2914 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z4001,Z928,Z928⟩,Z1560,(R Z2327 u125 125)⟩,⟨⟨(R u1 Z373 1),(R u126 Z3204 126),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),(R Z4074 u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,(R u121 Z2523 121)⟩,⟨⟨Z566,Z3427,Z566,Z566⟩,⟨(R u121 Z1261 121),Z4161,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1900 u69 69),Z2675⟩,⟨⟨(R u71 Z729 71),Z3927,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1423 u91 91),Z2132,Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,Z4019,Z978,Z978⟩,Z1593,Z2388⟩,⟨⟨Z431,Z3245,Z431,Z431⟩,⟨(R u7 Z1127 7),(R Z4094 u112 112),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1775 100),(R Z2567 u178 178)⟩,⟨⟨(R Z602 u5 5),Z3642,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1307,(R u70 Z1949 70),Z2691⟩,⟨⟨Z792,Z3947,Z792,Z792⟩,Z1468,(R Z2196 u171 171),Z2832⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3012 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z4038,Z1000,Z1000⟩,Z1622,Z2424⟩,⟨⟨Z480,(R u126 Z3303 126),Z480,Z480⟩,⟨Z1167,Z4123,Z1167,Z1167⟩,(R u100 Z1833 100),Z2594⟩,⟨⟨(R u6 Z635 6),Z3825,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1375,(R u71 Z1997 71),(R Z2747 u125 125)⟩,⟨⟨Z850,Z3965,Z850,Z850⟩,Z1508,Z2227,Z2850⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3099 u122 122) u123 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z4056,Z1041,Z1041⟩,(R u1 Z1650 1),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z528,Z3372,Z528,Z528⟩,⟨Z1212,(R Z4141 u112 112),Z1212,Z1212⟩,Z1852,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z679 70),(R Z3909 u91 91),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1391,(R u57 Z2067 57),Z2780⟩,⟨⟨Z889,Z3983,Z889,Z889⟩,Z1528,(R Z2299 u173 173),(R (R Z2885 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2890,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z3988,Z897,Z897⟩,Z1538,Z2306⟩,⟨⟨Z315,(R Z3104 u122 122),Z315,Z315⟩,⟨(R Z1053 u69 69),Z4062,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),(R u57 Z2493 57)⟩,⟨⟨(R Z552 u140 140),Z3380,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u57 Z1220 57),Z4147,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1876 u5 5),Z2649⟩,⟨⟨(R u7 Z701 7),Z3914,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1412,(R u57 Z2078 57),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2919 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z949 u91 91),Z4006,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1570,Z2340⟩,⟨⟨(R u65 Z402 65),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z4081,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,(R u121 Z2532 121)⟩,⟨⟨Z575,Z3469,Z575,Z575⟩,(R Z1291 u154 154),(R u6 Z1918 6),Z2680⟩,⟨⟨Z749,Z3932,Z749,Z749⟩,(R Z1450 u157 157),(R Z2141 u170 170),Z2811⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u57 Z2949 57),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z983,Z4025,Z983,Z983⟩,(R (R Z1609 u64 64) u160 160),Z2394⟩,⟨⟨Z448,(R (R Z3259 u123 123) u125 125),Z448,Z448⟩,⟨(R u71 Z1142 71),Z4099,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,Z2574⟩,⟨⟨Z613,Z3666,Z613,Z613⟩,(R Z1319 u122 122),(R u7 Z1965 7),Z2701⟩,⟨⟨(R u65 Z826 65),Z3952,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1479 u125 125),Z2209,Z2837⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3072,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1008,Z4043,Z1008,Z1008⟩,Z1629,(R Z2431 u112 112)⟩,⟨⟨Z495,Z3318,Z495,Z495⟩,⟨Z1190,Z4128,Z1190,Z1190⟩,(R u100 Z1838 100),(R Z2619 u179 179)⟩,⟨⟨(R u6 Z650 6),Z3897,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1380,(R u71 Z2004 71),Z2753⟩,⟨⟨Z863,Z3970,Z863,Z863⟩,Z1513,Z2236,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2903,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,(R Z3994 u106 106),Z903,Z903⟩,Z1543,Z2313⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z3122 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,(R Z4067 u91 91),Z1057,Z1057⟩,(R u65 Z1681 65),(R u57 Z2502 57)⟩,⟨⟨Z556,Z3386,Z556,Z556⟩,⟨(R u57 Z1229 57),Z4152,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1883,Z2656⟩,⟨⟨(R u71 Z714 71),Z3920,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1416,(R u121 Z2102 121),(R u126 Z2790 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2923 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z954,Z4010,Z954,Z954⟩,(R Z1582 u91 91),(R (R Z2377 u106 106) u112 112)⟩,⟨⟨(R u65 Z409 65),Z3231,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),Z4085,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1758,Z2557⟩,⟨⟨Z579,Z3517,Z579,Z579⟩,(R Z1295 u154 154),(R u70 Z1935 70),Z2684⟩,⟨⟨Z768,Z3938,Z768,Z768⟩,Z1456,Z2179,Z2815⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2956 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z990,Z4029,Z990,Z990⟩,Z1614,Z2401⟩,⟨⟨(R Z469 u106 106),(R u126 Z3291 126),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1150 71),(R (R Z4115 u106 106) u112 112),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1826 100),Z2583⟩,⟨⟨Z622,Z3756,Z622,Z622⟩,Z1330,(R u7 Z1976 7),Z2732⟩,⟨⟨(R u65 Z834 65),(R Z3958 u106 106),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1483,(R Z2219 u123 123),Z2841⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3076 u188 188),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,(R Z4048 u91 91),Z1022,Z1022⟩,Z1635,Z2437⟩,⟨⟨Z507,Z3327,Z507,Z507⟩,⟨Z1196,Z4133,Z1196,Z1196⟩,(R u100 Z1843 100),Z2627⟩,⟨⟨(R u70 Z667 70),Z3902,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,Z2025,Z2759⟩,⟨⟨Z875,Z3974,Z875,Z875⟩,Z1518,(R u100 Z2258 100),Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2909,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,Z3998,Z916,Z916⟩,Z1550,(R Z2323 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u126 Z3198 126),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),(R Z4071 u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1687,(R u121 Z2516 121)⟩,⟨⟨Z563,Z3422,Z563,Z563⟩,⟨(R u121 Z1251 121),Z4157,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1890,Z2665⟩,⟨⟨(R u71 Z723 71),(R Z3924 u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1420,(R u121 Z2109 121),(R u126 Z2794 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z974 u148 148),Z4016,(R Z974 u148 148),(R Z974 u148 148)⟩,(R Z1586 u91 91),Z2385⟩,⟨⟨Z421,(R (R Z3235 u64 64) u191 191),Z421,Z421⟩,⟨(R u7 Z1118 7),(R Z4091 u106 106),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1769 u36 36),(R Z2564 u178 178)⟩,⟨⟨Z596,Z3632,Z596,Z596⟩,Z1301,(R u70 Z1944 70),Z2688⟩,⟨⟨(R Z789 u112 112),Z3944,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1462,(R Z2193 u171 171),Z2821⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3003 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z997,Z4034,Z997,Z997⟩,Z1618,Z2420⟩,⟨⟨Z474,Z3297,Z474,Z474⟩,⟨(R u71 Z1156 71),(R Z4119 u106 106),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1830 100),(R Z2591 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3816,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1345 u155 155),(R u71 Z1991 71),Z2739⟩,⟨⟨Z845,Z3962,Z845,Z845⟩,Z1492,Z2223,Z2846⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3096,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z4053,Z1035,Z1035⟩,Z1639,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z525 u91 91),Z3353,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1204,Z4137,Z1204,Z1204⟩,(R u100 Z1849 100),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3906,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1388,(R u100 Z2049 100),(R Z2777 u62 62)⟩,⟨⟨Z882,Z3980,Z882,Z882⟩,(R u126 Z1523 126),Z2276,(R Z2882 u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2915 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z4002,Z931,Z931⟩,Z1562,(R Z2328 u125 125)⟩,⟨⟨(R u1 Z379 1),(R u126 (R (R Z3205 u122 122) u125 125) 126),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),(R Z4076 u91 91),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,(R u121 Z2525 121)⟩,⟨⟨Z567,Z3441,Z567,Z567⟩,⟨(R Z1263 u91 91),Z4162,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R Z1901 u69 69),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z730 71),Z3928,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1424 u91 91),Z2135,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z979,(R Z4021 u106 106),Z979,Z979⟩,Z1595,Z2389⟩,⟨⟨Z434,Z3246,Z434,Z434⟩,⟨(R u7 Z1129 7),Z4095,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1777 100),Z2568⟩,⟨⟨(R Z604 u5 5),Z3644,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1309,(R u70 Z1950 70),(R u100 Z2692 100)⟩,⟨⟨(R u1 Z798 1),Z3948,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1471,Z2197,Z2833⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z3013 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z4039,Z1001,Z1001⟩,Z1623,Z2425⟩,⟨⟨Z484,(R u126 Z3305 126),Z484,Z484⟩,⟨Z1172,(R Z4124 u112 112),Z1172,Z1172⟩,(R u100 Z1834 100),Z2604⟩,⟨⟨(R u6 Z638 6),Z3854,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1376,(R u71 Z1999 71),(R Z2748 u125 125)⟩,⟨⟨Z854,Z3966,Z854,Z854⟩,Z1509,Z2229,Z2853⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3100 u122 122) u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z4057,Z1043,Z1043⟩,(R u1 Z1656 1),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z534,Z3373,Z534,Z534⟩,⟨Z1213,(R Z4142 u112 112),Z1213,Z1213⟩,Z1860,(R Z2645 u123 123)⟩,⟨⟨Z682,(R Z3910 u91 91),Z682,Z682⟩,Z1392,(R u57 Z2070 57),(R u126 Z2781 126)⟩,⟨⟨Z892,Z3984,Z892,Z892⟩,Z1534,(R Z2301 u173 173),Z2886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2893,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z3989,Z898,Z898⟩,Z1539,Z2307⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3116 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),(R Z4063 u91 91),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1675 65),(R u57 Z2496 57)⟩,⟨⟨(R Z553 u140 140),Z3382,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u57 Z1223 57),Z4148,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1879,Z2651⟩,⟨⟨(R u7 Z703 7),(R Z3917 u106 106),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1413,(R u57 Z2080 57),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2920 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z950 u91 91),Z4007,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1575,Z2342⟩,⟨⟨(R u65 Z403 65),(R u126 (R Z3210 u122 122) 126),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1099 70),(R Z4082 u112 112),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1731 100),Z2537⟩,⟨⟨Z576,Z3472,Z576,Z576⟩,(R Z1292 u154 154),(R u6 Z1920 6),(R u100 Z2681 100)⟩,⟨⟨Z755,Z3933,Z755,Z755⟩,(R Z1451 u157 157),(R Z2142 u170 170),Z2812⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u57 Z2950 57),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z985,Z4026,Z985,Z985⟩,(R (R Z1610 u64 64) u160 160),Z2396⟩,⟨⟨Z450,(R (R Z3260 u123 123) u125 125),Z450,Z450⟩,⟨(R u71 Z1144 71),Z4101,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,Z2577⟩,⟨⟨Z616,Z3690,Z616,Z616⟩,(R Z1320 u122 122),(R u7 Z1967 7),Z2727⟩,⟨⟨(R u65 Z828 65),Z3953,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1480 u125 125),Z2211,Z2838⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3073 u64 64) u188 188),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1011,Z4044,Z1011,Z1011⟩,Z1631,(R Z2432 u112 112)⟩,⟨⟨Z496,Z3319,Z496,Z496⟩,⟨Z1191,Z4129,Z1191,Z1191⟩,(R u100 Z1839 100),Z2623⟩,⟨⟨(R u6 Z653 6),Z3898,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1381,Z2005,Z2754⟩,⟨⟨Z868,Z3971,Z868,Z868⟩,(R u126 Z1514 126),Z2239,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2906,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z3995,Z907,Z907⟩,Z1544,Z2315⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3123 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4068 u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1682 65),(R u57 Z2503 57)⟩,⟨⟨Z557,Z3388,Z557,Z557⟩,⟨(R u57 Z1231 57),Z4153,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1884,Z2658⟩,⟨⟨(R u71 Z717 71),Z3921,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1417,(R u121 Z2104 121),Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2924 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z958,Z4013,Z958,Z958⟩,(R Z1583 u91 91),Z2382⟩,⟨⟨(R u65 Z411 65),(R (R Z3232 u64 64) u191 191),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z4086,Z1105,Z1105⟩,Z1760,Z2560⟩,⟨⟨Z580,Z3603,Z580,Z580⟩,Z1296,(R u70 Z1938 70),(R u100 Z2685 100)⟩,⟨⟨Z771,Z3940,Z771,Z771⟩,Z1457,Z2185,Z2817⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3000 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z991,Z4031,Z991,Z991⟩,Z1615,Z2404⟩,⟨⟨(R Z471 u106 106),(R u126 Z3292 126),(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u71 Z1152 71),(R Z4116 u106 106),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1827 100),Z2586⟩,⟨⟨Z625,Z3757,Z625,Z625⟩,Z1340,(R u7 Z1977 7),Z2733⟩,⟨⟨(R u65 Z835 65),Z3959,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1484,(R Z2220 u123 123),Z2843⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3077 u64 64) u188 188),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z4049,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,Z2439⟩,⟨⟨Z513,Z3328,Z513,Z513⟩,⟨Z1198,Z4134,Z1198,Z1198⟩,(R u100 Z1846 100),Z2632⟩,⟨⟨(R u70 Z668 70),Z3903,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,(R Z2034 u36 36),Z2760⟩,⟨⟨Z876,Z3977,Z876,Z876⟩,Z1519,Z2259,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2910,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,(R Z3999 u112 112),Z921,Z921⟩,Z1552,(R Z2325 u125 125)⟩,⟨⟨Z368,(R u126 Z3199 126),Z368,Z368⟩,⟨(R u6 Z1073 6),(R Z4072 u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,(R u121 Z2519 121)⟩,⟨⟨Z564,Z3424,Z564,Z564⟩,⟨(R u121 Z1252 121),Z4158,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1892,(R Z2671 u36 36)⟩,⟨⟨(R u71 Z726 71),Z3925,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1421,(R Z2112 u106 106),(R u126 Z2796 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z975 u148 148),(R Z4017 u91 91),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1587,Z2386⟩,⟨⟨Z424,(R (R Z3236 u64 64) u191 191),Z424,Z424⟩,⟨(R u7 Z1120 7),Z4092,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1773 100),(R Z2565 u178 178)⟩,⟨⟨Z599,Z3633,Z599,Z599⟩,Z1303,(R u70 Z1946 70),(R u100 Z2689 100)⟩,⟨⟨(R Z790 u112 112),Z3945,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1465,(R Z2194 u171 171),Z2823⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3010 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z4035,Z998,Z998⟩,Z1620,Z2421⟩,⟨⟨Z477,Z3299,Z477,Z477⟩,⟨Z1158,(R Z4120 u106 106),Z1158,Z1158⟩,(R u100 Z1831 100),(R Z2592 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3817,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1346 u155 155),(R u71 Z1993 71),Z2742⟩,⟨⟨Z847,(R Z3963 u112 112),Z847,Z847⟩,Z1493,Z2224,Z2847⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3097,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z4054,Z1037,Z1037⟩,Z1640,(R Z2457 u176 176)⟩,⟨⟨(R Z526 u91 91),Z3357,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1207,Z4139,Z1207,Z1207⟩,(R u100 Z1850 100),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3907,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R Z2061 u112 112),(R Z2778 u62 62)⟩,⟨⟨Z884,Z3981,Z884,Z884⟩,(R u126 Z1525 126),Z2280,(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z2916 57),Z35,Z35⟩,⟨Z937,Z4003,Z937,Z937⟩,Z1563,Z2329⟩,⟨⟨(R Z391 u137 137),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1091 70),Z4077,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1716 u36 36),(R u121 Z2528 121)⟩,⟨⟨Z568,Z3443,Z568,Z568⟩,⟨Z1269,Z4164,Z1269,Z1269⟩,(R Z1902 u69 69),Z2677⟩,⟨⟨(R u71 Z732 71),Z3929,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1426 u91 91),(R Z2138 u170 170),Z2807⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2944 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z4022,Z980,Z980⟩,Z1598,Z2390⟩,⟨⟨Z437,Z3247,Z437,Z437⟩,⟨(R u7 Z1130 7),Z4096,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1778 100),Z2570⟩,⟨⟨Z609,Z3645,Z609,Z609⟩,Z1312,(R u70 Z1951 70),(R u100 Z2693 100)⟩,⟨⟨(R Z814 u145 145),(R Z3949 u91 91),(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1476 u125 125),Z2198,Z2834⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z3014 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,(R Z4040 u112 112),Z1002,Z1002⟩,Z1624,Z2427⟩,⟨⟨Z486,Z3308,Z486,Z486⟩,⟨Z1176,Z4125,Z1176,Z1176⟩,(R u100 Z1835 100),(R Z2615 u179 179)⟩,⟨⟨(R u6 Z644 6),Z3866,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1377,(R u71 Z2000 71),(R Z2750 u125 125)⟩,⟨⟨Z856,Z3967,Z856,Z856⟩,Z1510,Z2230,Z2854⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3101 u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z4058,Z1045,Z1045⟩,(R u1 Z1659 1),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z538,Z3375,Z538,Z538⟩,⟨Z1214,(R Z4143 u112 112),Z1214,Z1214⟩,Z1866,(R Z2646 u123 123)⟩,⟨⟨Z686,Z3911,Z686,Z686⟩,Z1393,(R u57 Z2072 57),Z2782⟩,⟨⟨Z894,(R Z3985 u91 91),Z894,Z894⟩,Z1535,(R Z2302 u173 173),Z2887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176658 ok2176658)
