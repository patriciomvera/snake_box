import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2434502 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131956428636256) (lf 286739) (lf 286739)) (lf 1417261) (lf 468418346611146760) (lf 131957033566408)) (node (lf 117110136316053) (lf 1482805) (lf 16040714439) (lf 811091)) (node (lf 10805813403) (lf 1548349) (lf 423388948615282714) (lf 3293473)) (node (lf 11476983971) (lf 141300197744825) (lf 778271) (lf 138548666662936))) (node (node (lf 368669) (lf 4228259887) (lf 12175328513094859710530) (lf 7584178277)) (node (lf 18143619768329) (lf 103366241058964) (lf 132506252353743) (lf 901182)) (node (lf 4228112411) (lf 95509714830349899919622172) (lf 68725987057755) (lf 3211577)) (node (lf 99517413531813) (lf 5570601027) (lf 123710025179345) (lf 119858847760436))) (node (node (lf 1812111379) (lf 16040583343) (lf 5436448837) (lf 13429734147099646853164)) (node (lf 7969822186296669536392) (lf 3825639449) (lf 1744981) (lf 3260675)) (node (lf 53328528793625) (lf 139100905971869) (lf 123709890977997) (lf 3342667)) (node (lf 26940786647049) (lf 55531042086981) (lf 7181475939) (lf 138550948364346))) (node (node (lf 46732801122323) (lf 132503030849705) (lf 6376005711) (lf 1974385)) (node (lf 102815008776339) (lf 864792845361676440) (lf 6375923735) (lf 3260687)) (node (lf 123708011454621) (lf 106115691405471) (lf 9298167940976811278492) (lf 3342703)) (node (lf 1400875) (lf 1026937276696404162) (lf 127558718357668) (lf 138551887888456)))) (node (node (node (node (lf 1335443) (lf 131956697071716) (lf 1335443) (lf 1335443)) (lf 401453) (lf 128107668906181) (lf 1925227)) (node (lf 954862087519248530) (lf 33538661720085) (lf 53331750412361) (lf 2072701)) (node (lf 10805813397) (lf 33539064504349) (lf 122610379350171) (lf 3309861)) (node (lf 55528894275619) (lf 141300197728433) (lf 123160269373598) (lf 109962437656616))) (node (node (lf 1679517) (lf 4228243495) (lf 120410282221763) (lf 8389484645)) (node (lf 252219172996677640) (lf 1515671) (lf 132506252353737) (lf 141304224686273)) (node (lf 10805829787) (lf 139101174472891) (lf 68725718605901) (lf 3350935)) (node (lf 810742502202319010) (lf 6644392003) (lf 123710025113761) (lf 128654940913716))) (node (node (lf 3422740499) (lf 62125695688745) (lf 630853) (lf 7584211051)) (node (lf 50031738724379) (lf 3825541145) (lf 50583239802948) (lf 3178761)) (node (lf 53330676293661) (lf 9298023808194401632412) (lf 139103053766869) (lf 3178845)) (node (lf 3837174995301750308872) (lf 112713432342723) (lf 7181459491) (lf 123158187999296))) (node (node (lf 46732801187861) (lf 132504104607917) (lf 7449731147) (lf 132507192074449)) (node (lf 837756402579759250) (lf 279256166205636634) (lf 6308806678) (lf 3195157)) (node (lf 1008911880453079196) (lf 12819325087) (lf 53332690034767) (lf 92369177608216)) (node (lf 102815948431523) (lf 4899528771) (lf 7584161893) (lf 1736788)))) (node (node (node (node (lf 40134926082057) (lf 2064508) (lf 40134926082057) (lf 40134926082057)) (lf 11611234469) (lf 8560262138234951729288) (lf 7181459499)) (node (lf 1252017190694215698) (lf 270245118056103956) (lf 62128917192781) (lf 17181941980)) (node (lf 14832345237) (lf 35738221977645) (lf 999920078253801626) (lf 3162411)) (node (lf 55528894341157) (lf 7121298999747529801888) (lf 53332690051153) (lf 125355600674856))) (node (node (lf 647199) (lf 11879702695) (lf 129206509461699) (lf 8389484589)) (node (lf 119307280507017) (lf 1368215) (lf 6107603027) (lf 141304157569216)) (node (lf 10671579287) (lf 139100906021037) (lf 53332555767837) (lf 3260741)) (node (lf 25841275035683) (lf 1613893) (lf 123709622460577) (lf 109963645616186))) (node (node (lf 3025491222364862709779) (lf 11215908654132681343016) (lf 14832738507) (lf 7449960495)) (node (lf 10404368998033204142098) (lf 12416622745) (lf 119311307415701) (lf 3195149)) (node (lf 10625756967207516225564) (lf 4362592315) (lf 123709890928845) (lf 3195235)) (node (lf 128105521160359) (lf 125907840311491) (lf 6778806309) (lf 131954281152576))) (node (node (lf 86321931657363) (lf 1080969475564880040) (lf 4058707078566841499718) (lf 141303419314353)) (node (lf 1946378261) (lf 105016045559963) (lf 123709622395033) (lf 3277079)) (node (lf 2617548835) (lf 35738356260897) (lf 6510338079) (lf 109961363914776)) (node (lf 129204361715875) (lf 13423403202) (lf 7584161865) (lf 123159932829786)))) (node (node (node (lf 110512261243017) (lf 12684992677) (lf 58829979623499) (lf 15973834954)) (node (lf 10671546515) (lf 103915996881045) (lf 12396716473473078771788) (lf 16980345020)) (node (lf 2214846487) (lf 68723839311901) (lf 122060489179290) (lf 3178801)) (node (lf 125905424130211) (lf 9445602264933327044768) (lf 53332622835744) (lf 138549740404776))) (node (node (lf 1695919) (lf 12819226795) (lf 1053955576194228418) (lf 8389533773)) (node (lf 119309428007061) (lf 35737953542169) (lf 680003) (lf 3187075)) (node (lf 14966579351) (lf 139101174472885) (lf 68725718556701) (lf 3227975)) (node (lf 11745435815) (lf 55530505150531) (lf 9445746397716005191840) (lf 125356808634426))) (node (node (lf 84672462880915) (lf 97318524526761) (lf 990906280989769924) (lf 131957436268750)) (node (lf 120407194837147) (lf 106115288703145) (lf 120960776315028) (lf 3326221)) (node (lf 123705863954585) (lf 4228341791) (lf 139103322218653) (lf 3342701)) (node (lf 8560118009301034123428) (lf 125908377215173) (lf 468429893160960036) (lf 125357748158536))) (node (node (lf 117108525670547) (lf 3557187603) (lf 16040730831) (lf 1085498367650955440)) (node (lf 6241394717) (lf 104466222637210) (lf 1794139) (lf 3277083)) (node (lf 6644097059) (lf 292768064666533920) (lf 6376087583) (lf 125354526933016)) (node (lf 1053937981860438178) (lf 44535120453641) (lf 132506789388489) (lf 138553095848026))))) (node (node (node (node (node (lf 548883) (lf 138553498501216) (lf 548883) (lf 548883)) (lf 3288703019) (lf 128106595147973) (lf 131957033566376)) (node (lf 117110136348821) (lf 31339638579221) (lf 16040845519) (lf 811059)) (node (lf 10537361557) (lf 35738222026805) (lf 414381199000682522) (lf 3178789)) (node (lf 93469629776035) (lf 141300197744801) (lf 123710025195727) (lf 98967321215016))) (node (node (lf 630813) (lf 7449485359) (lf 113813212455107) (lf 8389533803)) (node (lf 18143619751945) (lf 846777897163456660) (lf 123709085556937) (lf 770110)) (node (lf 6375596059) (lf 106115557187765) (lf 53332555816989) (lf 3309881)) (node (lf 125905692598437) (lf 6644342851) (lf 141302345490649) (lf 123157382692916))) (node (node (lf 3422724115) (lf 8781505959783715651750) (lf 6241787981) (lf 13429788193594112835628)) (node (lf 7969822190145161576584) (lf 35737953443865) (lf 51132995624981) (lf 3293443)) (node (lf 53330676293663) (lf 7084401006900703232156) (lf 139103322218715) (lf 3178833)) (node (lf 3837174995301750325284) (lf 11953868503918762827842) (lf 6778806339) (lf 109964048269376))) (node (node (lf 29139004497941) (lf 132504104607919) (lf 7449747535) (lf 7584211025)) (node (lf 120407194820755) (lf 1531963) (lf 6308905030) (lf 3293455)) (node (lf 123708011454617) (lf 12953575599) (lf 9298167940976408625308) (lf 3252619)) (node (lf 10994736874783114616866) (lf 1026937276964839618) (lf 15369535652) (lf 119860995244116)))) (node (node (node (node (lf 1597587) (lf 138553766936676) (lf 1597587) (lf 1597587)) (lf 368677) (lf 128107668971721) (lf 7449960523)) (node (lf 1237015) (lf 270246767524986916) (lf 62128917192783) (lf 8389369917)) (node (lf 12684894365) (lf 68723570860085) (lf 121510733373595) (lf 3211559)) (node (lf 29140078370853) (lf 141300197728417) (lf 123160269275294) (lf 116559507521576))) (node (node (lf 1679533) (lf 7449468967) (lf 129206375243971) (lf 7181475917)) (node (lf 88520954929301) (lf 12819161239) (lf 1008921229322191048) (lf 141304224555201)) (node (lf 10805829783) (lf 103916399665325) (lf 68725718605853) (lf 3178821)) (node (lf 1026915284316102818) (lf 13356277955) (lf 141302345490593) (lf 131953475846196))) (node (node (lf 5570224147) (lf 35737416605737) (lf 761933) (lf 7584211023)) (node (lf 50031738740763) (lf 11511056563710483300376) (lf 50583239802900) (lf 3211529)) (node (lf 53330676293657) (lf 9298010295745849426076) (lf 121510733455517) (lf 3277149)) (node (lf 97318121824421) (lf 117111478853827) (lf 13060772240729089523746) (lf 125357211287616))) (node (node (lf 10182836931263069331474) (lf 132504104607913) (lf 6375989319) (lf 132507192074417)) (node (lf 981871590655615122) (lf 279256166205571098) (lf 123709622493385) (lf 3227925)) (node (lf 1008911880453079192) (lf 864796144299262110) (lf 6510338139) (lf 98966247473176)) (node (lf 129204227498147) (lf 5302198343) (lf 62129454227497) (lf 128657088397396)))) (node (node (node (node (lf 145138219417609) (lf 131957099724906) (lf 145138219417609) (lf 145138219417609)) (lf 12684992683) (lf 8560262142083443769480) (lf 61030076801099)) (node (lf 87421443301523) (lf 270246767524872212) (lf 62128917192777) (lf 17181941948)) (node (lf 14832607389) (lf 35738221977629) (lf 122060556427418) (lf 3195179)) (node (lf 10773348923201055662114) (lf 9445602264933595545776) (lf 53332690051105) (lf 1376296))) (node (node (lf 148439304618014) (lf 12819243183) (lf 129207314800843) (lf 8389533797)) (node (lf 101715631349909) (lf 104465954029718) (lf 5704933443) (lf 141304157438144)) (node (lf 12819095707) (lf 139100906021021) (lf 68725987057741) (lf 3342661)) (node (lf 161631296610338) (lf 46734143692867) (lf 141302345441441) (lf 116560715481146))) (node (node (lf 10134659219) (lf 11216124826914795126824) (lf 14027432133) (lf 13503521126143666798638)) (node (lf 10404369013426501156891) (lf 12953526441) (lf 121510330671253) (lf 3244301)) (node (lf 106113677910173) (lf 4362592303) (lf 139103322218709) (lf 3228003)) (node (lf 128104984289445) (lf 125908377182403) (lf 55531981545509) (lf 138551351017536))) (node (node (lf 99516071190675) (lf 1080969475564863656) (lf 14027448523) (lf 132506789224625)) (node (lf 6241361947) (lf 103916399583387) (lf 123159866671304) (lf 3162395)) (node (lf 2885984291) (lf 35738356162593) (lf 6510338127) (lf 116558433779736)) (node (lf 129205167055019) (lf 13826064583) (lf 7584161833) (lf 125358956118106)))) (node (node (node (lf 11275534473) (lf 846773498580123812) (lf 50033081278531) (lf 15973834922)) (node (lf 86871620378770) (lf 103366442524836) (lf 114912858317001) (lf 140754468700348)) (node (lf 4228128799) (lf 68723570810925) (lf 1810525) (lf 3211569)) (node (lf 99517413499043) (lf 9445602263833815416992) (lf 53332488618016) (lf 102266661453876))) (node (node (lf 13825851550) (lf 16040452267) (lf 1679437) (lf 8389533741)) (node (lf 6789122479188201341064) (lf 4362543157) (lf 679955) (lf 3195139)) (node (lf 14966841503) (lf 139101174472877) (lf 105180088500219139439820828) (lf 3342663)) (node (lf 11745419427) (lf 55531042021443) (lf 9445746397716005126304) (lf 1523770))) (node (node (lf 1220629) (lf 106114751783085) (lf 1695823) (lf 131957436268718)) (node (lf 102814874558611) (lf 106115288703129) (lf 118761551593620) (lf 3162383)) (node (lf 123708011454623) (lf 11732417495893935505438) (lf 139103053717709) (lf 3162479)) (node (lf 8560118005452542083208) (lf 125908377247941) (lf 128108474179749) (lf 1638472))) (node (node (lf 117110136283283) (lf 3959840803) (lf 14966972619) (lf 1153054011731607728)) (node (lf 4093878293) (lf 855787295844155546) (lf 52233044189211) (lf 3178785)) (node (lf 6644129827) (lf 292768064398032928) (lf 6376087631) (lf 1245208)) (node (lf 1053944579064430763) (lf 468418346611163204) (lf 132506789388457) (lf 125359358771296))))) (node (node (node (node (node (lf 548899) (lf 1867876) (lf 548899) (lf 548899)) (lf 3020251173) (lf 128107668906183) (lf 128108407095464)) (node (lf 810733705035423890) (lf 33538661834773) (lf 8781650092566125297862) (lf 679987)) (node (lf 12684861595) (lf 68723839311931) (lf 423388398255423514) (lf 3195173)) (node (lf 1351717) (lf 141300197728441) (lf 123710025195679) (lf 102265856147496))) (node (node (lf 147339658756124) (lf 4228243499) (lf 120410416455883) (lf 7584178253)) (node (lf 252215324504653832) (lf 1564857) (lf 132505178579145) (lf 7382745150)) (node (lf 4228112407) (lf 106115557187757) (lf 51133398294605) (lf 3277117)) (node (lf 125906229469349) (lf 5033746499) (lf 123710025179297) (lf 125356405981236))) (node (node (lf 5570207763) (lf 1450033) (lf 663629) (lf 13429788190295175299116)) (node (lf 7969822190145161560200) (lf 4362543145) (lf 46734814781461) (lf 3326211)) (node (lf 35736342732825) (lf 9298023808194401697964) (lf 123709890977949) (lf 3211601)) (node (lf 3837174991453258285064) (lf 11953940561512800755778) (lf 6778806307) (lf 116561118134336))) (node (node (lf 46731190542357) (lf 106114751766697) (lf 5302214727) (lf 508967238012370992)) (node (lf 120409073901723) (lf 34638710399003) (lf 6308904982) (lf 3326223)) (node (lf 864779649745649816) (lf 12953575583) (lf 1826911) (lf 3187075)) (node (lf 102816082665643) (lf 1026937276964864197) (lf 127558718357668) (lf 123159530176596)))) (node (node (node (node (lf 1597603) (lf 1917034) (lf 1597603) (lf 1597603)) (lf 499757) (lf 7969930299079227113608) (lf 7449960491)) (node (lf 1677910035) (lf 270246767524986900) (lf 53331750395977) (lf 8389361724)) (node (lf 14832378013) (lf 68723570860077) (lf 122610245001371) (lf 3227943)) (node (lf 55528357437477) (lf 141300197695649) (lf 122610177917086) (lf 119858042454056))) (node (node (lf 13691617436) (lf 7449600047) (lf 129207314784459) (lf 7181475885)) (node (lf 119307280507029) (lf 1564839) (lf 1080978823360118984) (lf 141303419248833)) (node (lf 12819112095) (lf 103916399665309) (lf 53332555767885) (lf 3195205)) (node (lf 1026919682631049378) (lf 13624713411) (lf 123709890896033) (lf 138550545711156))) (node (node (lf 3422773267) (lf 62125695672361) (lf 14027432139) (lf 7584210991)) (node (lf 50031738707987) (lf 12953526453) (lf 46734747664404) (lf 3227913)) (node (lf 10625612834976808796184) (lf 9298023808193998979228) (lf 139103053766861) (lf 3342685)) (node (lf 128104447402149) (lf 125907571876035) (lf 1876069) (lf 1572928))) (node (node (lf 10182981046451145187346) (lf 864788446912544936) (lf 7449731143) (lf 132507191877809)) (node (lf 1286173) (lf 270248416591036442) (lf 123709622493337) (lf 3277077)) (node (lf 1008911880453062808) (lf 1581121) (lf 6510338127) (lf 102264782405656)) (node (lf 129205167038635) (lf 1468216364308684866) (lf 7047258185) (lf 131955623329876)))) (node (node (node (node (lf 145140366901257) (lf 138554169589866) (lf 145140366901257) (lf 145140366901257)) (lf 11879686309) (lf 8560262142083443753096) (lf 495454789460115498)) (node (lf 10268893331) (lf 103916265447573) (lf 12396644407632502292552) (lf 140754468700348)) (node (lf 8117414157133615939732) (lf 68723839311925) (lf 999920078253801626) (lf 3244331)) (node (lf 95119098552483) (lf 9445602264933595545760) (lf 53332622934096) (lf 128654135607336))) (node (node (lf 1433759) (lf 16040468655) (lf 129207314768067) (lf 7584129101)) (node (lf 119307817394325) (lf 1515577) (lf 5704933395) (lf 141303352131776)) (node (lf 14966579355) (lf 106115557138605) (lf 68725987057693) (lf 3162439)) (node (lf 96218610196643) (lf 55530236715075) (lf 9445746397716005191888) (lf 119859250413626))) (node (node (lf 10403094675) (lf 11216124835161333678124) (lf 14832771277) (lf 132507192090831)) (node (lf 87421711769747) (lf 12953526425) (lf 120960776315076) (lf 3260685)) (node (lf 123705863954589) (lf 4362592287) (lf 123709890928797) (lf 3309923)) (node (lf 128105521225897) (lf 117111747322053) (lf 57731139018789) (lf 116561655005256))) (node (node (lf 117108257235091) (lf 3959857203) (lf 14027448519) (lf 1153054011731804368)) (node (lf 2214830101) (lf 105015911211163) (lf 119311240331416) (lf 3195163)) (node (lf 6644080675) (lf 35738221944865) (lf 6510338079) (lf 119856968712216)) (node (lf 129205167022243) (lf 13826056386) (lf 62129453998121) (lf 1785946)))) (node (node (node (lf 13423018121) (lf 1433647) (lf 58829979607107) (lf 130857655943338)) (node (lf 1253401) (lf 103366442524820) (lf 123709085573321) (lf 7449862207)) (node (lf 6375612447) (lf 68723570810909) (lf 53332555817045) (lf 3309873)) (node (lf 125905692565667) (lf 4765294659) (lf 123710025212113) (lf 105565196386356))) (node (node (lf 1204243) (lf 12819226791) (lf 5436448843) (lf 8389435469)) (node (lf 7969714099905612644488) (lf 31339638497305) (lf 6107586627) (lf 3219847)) (node (lf 8191210140627843104918) (lf 139101174472861) (lf 105181121531399715726917660) (lf 3162443)) (node (lf 95668787273890) (lf 46734412161093) (lf 9445746397715736690848) (lf 128655343566906))) (node (node (lf 29138736029715) (lf 132503030849709) (lf 5436465227) (lf 131957436039342)) (node (lf 120407060603027) (lf 101716973658265) (lf 120960574849172) (lf 3211535)) (node (lf 106113677893785) (lf 12953575611) (lf 139103053717661) (lf 3285391)) (node (lf 8560118009301034123400) (lf 954875284611965122) (lf 15571132612) (lf 128656283091016))) (node (node (lf 99516339658901) (lf 3959840787) (lf 16040714443) (lf 9445818464106941382832)) (node (lf 6241361941) (lf 103366643761306) (lf 51133398278171) (lf 3211553)) (node (lf 11208532131) (lf 292766964886405152) (lf 6376087583) (lf 128653061865496)) (node (lf 1053944578930204834) (lf 468414498119122952) (lf 128108474212521) (lf 1835104))))) (node (node (node (node (node (lf 141841429446674) (lf 128658162139236) (lf 141841429446674) (lf 141841429446674)) (lf 368683) (lf 128107132035269) (lf 131957033337000)) (node (lf 954848893111279762) (lf 29140480991253) (lf 1712209) (lf 6577340466)) (node (lf 14832345243) (lf 33539064504365) (lf 122610379350219) (lf 3227941)) (node (lf 29139809902627) (lf 106115557105825) (lf 123160269373646) (lf 105564391079976))) (node (node (lf 1417373) (lf 7449468971) (lf 129206509478091) (lf 7584178221)) (node (lf 252219172996694024) (lf 1515687) (lf 132506252353741) (lf 141304224686305)) (node (lf 6375858207) (lf 106115557187741) (lf 68725718605909) (lf 3277119)) (node (lf 125906229502117) (lf 6644359235) (lf 141302345490641) (lf 1474612))) (node (node (lf 1812127763) (lf 35737416622121) (lf 6241755205) (lf 1957999)) (node (lf 1269787) (lf 4362543129) (lf 51132995510293) (lf 3350935)) (node (lf 53328528777241) (lf 9298023808194401697948) (lf 121510733455565) (lf 3342673)) (node (lf 3837174995301750325256) (lf 11953940565911115702338) (lf 7181459523) (lf 119859653066816))) (node (node (lf 46732801155093) (lf 132503030833321) (lf 6375989323) (lf 141303419363561)) (node (lf 120409073868947) (lf 279256166205636650) (lf 5503500310) (lf 3178773)) (node (lf 1008894837821505688) (lf 12819325103) (lf 6510338139) (lf 3219847)) (node (lf 129204361732267) (lf 1630279) (lf 1908841) (lf 125358553464916)))) (node (node (node (node (lf 13020446866) (lf 1966192) (lf 13020446866) (lf 13020446866)) (lf 11879686315) (lf 8560226109437932765320) (lf 7181459531)) (node (lf 2080579607) (lf 252230719546621972) (lf 62127843418185) (lf 141304224522429)) (node (lf 12684861589) (lf 68723570860061) (lf 122060556427466) (lf 3309863)) (node (lf 55528894308389) (lf 141300197630113) (lf 1843297) (lf 123156577386536))) (node (node (lf 385055) (lf 11879702699) (lf 120410416439491) (lf 8389484621)) (node (lf 119307817394327) (lf 1564823) (lf 696403) (lf 141304157569248)) (node (lf 14966595743) (lf 139100906021045) (lf 68725987057749) (lf 3227973)) (node (lf 1368103) (lf 111063963566275) (lf 141302345441489) (lf 105565599039546))) (node (node (lf 5570256915) (lf 62126769446953) (lf 13758980293) (lf 7449960527)) (node (lf 10404224882845128286226) (lf 12416622761) (lf 50583239688212) (lf 3178765)) (node (lf 10625756950164884652056) (lf 1564735) (lf 139103053766813) (lf 3318163)) (node (lf 128104984289447) (lf 117111747289283) (lf 6778806341) (lf 128655746220096))) (node (node (lf 10182981059645553156114) (lf 1080961229026328744) (lf 7449862223) (lf 141303419314385)) (node (lf 2214830107) (lf 279255615845777434) (lf 119311307448473) (lf 3162391)) (node (lf 1335331) (lf 35738356260913) (lf 794719) (lf 105563317338136)) (node (lf 102816082649251) (lf 113812943986883) (lf 7047258153) (lf 138552693194836)))) (node (node (node (node (lf 145140367032329) (lf 138554572243056) (lf 145140367032329) (lf 145140367032329)) (lf 12685025453) (lf 1663051) (lf 131407411765419)) (node (lf 10671562903) (lf 101716973625493) (lf 12396716465226540220488) (lf 140754468700348)) (node (lf 1302559) (lf 68723839311917) (lf 120960977551514) (lf 3309867)) (node (lf 99517145063587) (lf 9445602264933595480224) (lf 53332622934048) (lf 131952670539816))) (node (node (lf 1695903) (lf 11745452199) (lf 981897982156300482) (lf 7584129069)) (node (lf 119307280490633) (lf 35737953542185) (lf 745555) (lf 3162371)) (node (lf 12819095703) (lf 106115557138589) (lf 68725718556749) (lf 3211591)) (node (lf 11342766243) (lf 46734412128323) (lf 8302034753247350751392) (lf 123157785346106))) (node (node (lf 10403111059) (lf 11216124835161333661736) (lf 14832738501) (lf 132507192090799)) (node (lf 102815008792731) (lf 12416524441) (lf 990910679573102740) (lf 3293453)) (node (lf 106113677910169) (lf 4228341807) (lf 139103322218701) (lf 3309933)) (node (lf 6789194545579406164104) (lf 125907840344261) (lf 6778560549) (lf 123158724870216))) (node (node (lf 99516339626131) (lf 3557187619) (lf 14966989007) (lf 1153054011731804336)) (node (lf 4093911069) (lf 104466222637226) (lf 123159866572952) (lf 3244315)) (node (lf 3422871587) (lf 292768064666533936) (lf 778331) (lf 123155503644696)) (node (lf 837765199746654370) (lf 1646665) (lf 7047028777) (lf 131956025983066)))) (node (node (node (lf 13423149193) (lf 3288719399) (lf 12175256455500821782594) (lf 15772237994)) (node (lf 18143619768341) (lf 101167217803412) (lf 132505178595529) (lf 901214)) (node (lf 2080595991) (lf 95507501207548606221221916) (lf 53332555817037) (lf 3277107)) (node (lf 125906229436579) (lf 5033730115) (lf 141302345490653) (lf 116560312827956))) (node (node (lf 1543675923) (lf 16040452263) (lf 5167996997) (lf 8389435437)) (node (lf 7969822190145161576596) (lf 3825639465) (lf 6107586579) (lf 3227907)) (node (lf 1318945) (lf 139100905971885) (lf 123709890978005) (lf 3195211)) (node (lf 1384489) (lf 55531042054213) (lf 9445746396616225063072) (lf 131953878499386))) (node (node (lf 46730922074131) (lf 106114751783081) (lf 5436465223) (lf 131407344681134)) (node (lf 120409073885339) (lf 106115288604825) (lf 990910679573102740) (lf 3244303)) (node (lf 123705863938201) (lf 106115691405487) (lf 8265136760400524181660) (lf 3309935)) (node (lf 8560118009301034107016) (lf 1026932878649893058) (lf 15571132580) (lf 131954818023496))) (node (node (lf 117108525703317) (lf 11289668610479358230546) (lf 14966972615) (lf 1153054011328954544)) (node (lf 6241624093) (lf 104466155389082) (lf 423388948615282762) (lf 3277089)) (node (lf 11476967587) (lf 141300197744829) (lf 778319) (lf 131951596797976)) (node (lf 1053944579064422562) (lf 468418346611163144) (lf 132506789159081) (lf 128657893703776))))))
set_option maxRecDepth 524288 in
private def p2434502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x268e4d189a5934a0b1415d8782934b1e1c15f879c93471a8c1a887c50f0e1e743e487cb0f8e12bc13a818f0516147417285008e9f0c0c3a749a18ade15dc3f8499f88ee11fc209499d8922122c41d499b81060cdc14e4999859200440e44997825e059a4cac23b047e060a4c9c1f50c35233e311877e90ef04d407447658eca204c31488088ecf120c32e8589806a162a2c3c589006e161a3b2c6230c66201a3b1c20f0c351d7648c86330f491d562f1873f82fe1cfa3a9c18f10a11d4614f829d043206aa3a7c275056e063c14542c382960b0c1be473f842206a2398c6ab119d1ca61ae8876804b1ca401240078e52001a019c74f00651b0e3a786c28e031d3c38046d58eba1b52362c75d0d891b063ae86c08e3f1d7439846e18ec61b8235fc7630d7d1c1e3b187068dd71d8c37546cd8ec61b322e5c7670b951c4e3b3873e8e231d9c38947058ece1c12374c7670dd11bbe3b287108dc71d9437745cb8ea2172a370c7530b951b663aa85ca84ff1c7c13f40338dc600ca36ac6e10065009636c80248da71b4c01246c58daa0092003c6c5000d1b0e36180068d831b0400346bf8d7e001a4c8c6a9118d10e622784388573052c15c837890eb1aa443a498f8032030a4c6c4330a1d262e2dd85b502c613d24c4c67708f219fa4a8c9510fd9261e00c80c4930b068c0ef46dd82020e52368c9750c9e00cc36e87670da218c4317802493070f341d749818c32113c2ee497f83da0bda4bec0fd0d191b6e36d803292f7115c2f14979890e16624bbc3ff08020e741e349758a6a25ce18e868c92e315d4351496f80c60c74146496d81fa0a3236bc0250e9e1b5a4b5c577096e138a4b4c5210fc5251e4a387e692cf09ac2ff86768d771aec003472f8ec61cba4b2c1f305ed258e18082f68e5b1d9c3964961803202ea4afc18105ed257610882f692b70f5c2f245e1833217824acc3cd0bb9255e094810102cd255631087ea92a70ec4243840c92a3188c3f549498fda25243f7467d8d5a12a433e486985a60c8c434494f87ae17724a6c08b0565252e11b861a8e6b1d9439a49498c661f9a4a3c6330fd924b629a892d0d1925162c086a2928708ec0fc49418aba156c01645598aae1564016493f805200ac1a1493d853e0a6c087808692771ef418287ce9273085c1a149378b82203236dc7650db510e61d684388eb71d943ad493584ea0a2a499c1f50c3d24c634284ca925f199c30c492d81ee165a495c1a50bc524a616f8390924f191c3504925882e1862491c5f9103524862b5869e923f0d4435046df8dbe00ca378c0330dc21d743788090923b1aa433d491b896e139248cc30b0d19245e34f86470cf5245632e8618922702040624911869e1a8a487c3710b2d24360c785d89217191c34f485390a600ca484c067051d241e2498594920b016c479490386021a32480c18f052523fe25784e491fb12bc26448fb8926159c2ca48f98c921a7a47bc5ed109923d6180869891e712bc26548f182821662477c56f0d3d23b625c86b6838307041be48eb87621372474c53111cf12cc25a883091cb152434846bb8ece1aea41dc83b0065238e031828c91c3019c43d48df857609d4181828a8d9f1b3c01248dd8aca16ea2eac5d509991ae625788da8d6f1ae435b48db80ce132a46cc3150d19235e033828c91ab00cc32986e30e9e1d7a1a3c3ad089e0f8a1a2c347004e0d12469c6a910e31a4c438885c91a3129c33f485d867a2172467c8cf0aae1a42467c6910d26156442e48cd8e7a10da465c45707b9232622b83e2918f1a44349833b107d231615e8011015120fe2a7883e91870b7c0b180c2918313c42de48bf86720a7245ec26b072522ee0cc85de9173159c2cb48b78aa60f6426f48b5843200b2459c03306b61b843ae872691630cfc34946978a861a5a44bc5490d31217e0d2885e88c3118444b486385b2218a457c5530d2122b612f839091570c8c14d46e585b209ac1c846c780661b1c37248a986160ba2453c4930b31229634284cc91470cbc34c48a186721a5244fc02d113b0f6c2f1489b847a00ea44cc5730b32225e231869e912b12a42ff867e91270f5426a46f38eca1bca448c6a308de1a82447c03301a21b7437ac7670de922362b786a29117108c1d7488989c611b434f48878c961a7a442c26b0731220e19782f8910306942fe85de90ff1a9c348487d87b600b243dc4af099921e6182868c90ef0ca417c487586521a4a439c3cf09a921c62ad869090df198c200486d8aca1a8a435c56b0d4521a60d2829a90cf0cbc3494865834a177a431c26b0735218629f851290bf17ec2ef485d867600b242dc3d90bc92166290868c8e1b1d8c38648578aa61a5a42ac5f907b21052429c6df0e731d8c39c485184ea0c2c145484f88ae00b2426c3bf0bb1212e228861e90930cd4016473d88a21a4220fc39f087e107c1e2873d0eca1caa421c6cf1085211e0738512908b0efc26448438c6e0092420c061099520fe2a6802c907b11f430f483b8dba1af601286bd0da120e631087fe906f1ae403086b78d6e001a41ac4350c3d20ce0348831800e009435b87650d9d20be1988698905b0c8c17c482b87de10bc1d74829800e00cc35d87670db9209e36e8032904b18cc4004823875a1862410c2d70185207e0c285e2903b0f4c2f1481b87b2177240cc08109b5) (q (ReplayFast.packedGroup 6 0x209a514c05b09b1288608f82bf1441289e2448598944b15cc4e084610a6611942cc4a238c22078a510c4f9143f2464299897506ae0d6413a830b126a26d450a81870d7a1b5c17688270e2e15cc0f186d10d3d28761ec84d4943724d44da8187106128662b7835106ae0d6450989b50d79011e25d804709c9285e1e984d4942b09d44da828d0d8a010437c80d094271bf44138461029a1662508c11b0b2d282e08f8a0b13e2283e13a830b05ce1a8430681e10c8e186c3ff4a0b9416047a444c57f1111283623684e29417282c4f8878e94170d5c1ac84f914130afc13a830b1232274c49a89e5051a112c0c3806109861b3c36986bf0d0e1bcc37785c701a2280e0f182ec93e314bc48c49c18ae627c21dbc6db076e209a08fc11f1382280a503c99d0b29281603280a894071e8c44687ad06a2231c3ce405f8db6209c4ea805f13fa132a02fc06500be0ede36783b70d7527d62b788fe9383047c4e0880313ea23943f24a0191e6111c26649f58f1e231c3e483510d461a8415b846f060627d408e837893ff200432487fe9383270440849fd896612d435d49ed830207da374c3590dd127064e0811f13da231c4d249f3877e13324f6c8c713d9269e4f9814d134d0056366801493f7088c11581c293f3089c41d46d98d0e13341d186d893eb13e44fa49f78db6209c36789d50782133a4f7c6db0dbe209c36789d5076e210435f49ed93de15bc4f649f593ca09d434986910602146c17482e7111e210625a8840876f12cc1db84c893db09d4351835906ae0d444f289b5134e27cc4f6814c93e71bec37e86db13aa27c6230859493df09d427c878706a20c0c35086a30aea15cc4f2828d05d20b9c030888e93db1a4c18088d693d72024324880693d31f3c32487d093cf07ac30d49e584ea0c244f1c0690519270608f89c11021278600881c693bf1bd438881e305da010406849dd8e7e186a4ecc0110801270647289c0937b19444de49c18f160afc4e085750ae61a4441f89d90f8a0cec34949d984ea0d4418189d893b7063c49a488f844e223a4ecc28d05d20ddc15c8379008203bc123806d0dd61b7a4e0c8c713921f1221fc47b0871032e25884c90a0213fc351869f019610fc23489c093af194435049d58a6214b435e49d3857e26d613a89b493a30a3c262c681098a17620c5c1870316239a4e7c51d0962236a4e6c4b3096a1ada4e5c52d137d12fe25f86be93930d4435149c78c8600943ac49c58b8e12f4343451f8a3e26fe2468594936f093c1bb49b5860e062c14547358392071c0b881b28e571cd4395445d88ba23364a0869088bb1a4c10c82130bc6186c30f83d308fa233208fc11f13421e9c3fa87fd0d460d641ab8351096e1fa428e88db08b926be0c285de8dc3093c15b8376823f130408f85cd13421b843fc88030f5a1e6425b82750c261a1a370c6e1135d26a632489208dc3268437086a306a221c43c346e1934226a42e686a306a227143518351098226d4309c6a306a20d5c1ac869f0d02138c27283a708da0b9436f81870c261b824d4c2750d0e12dc35183511389047e4d082e3023e26dc4d4880a9373092433249a98d460d4443887ca8c271afc30989a8936f0b8c08f84c1134226dc3fc88030f5a1e6425b89b8937b209c31586bc936f26dc4d7c9af0f4526de4db89bf1379271643887c693870d644e0c357107526fe13a89bb896e1a1a4dbc9b7134226ec4dec78d10e21d3c3e349bb937621c44d6878693771a0426089b9831e1d3c27184e505ca1a8a4dbc78f0e9e26d643887c89367027c2cb49b186021a6a4d7c8710f3a26b61a8888c819b033441849ab8dd61b4a172c12506ae1a7c23686d50db61bb437f89ab0a02165c06482e4935709d4291851f0d9e0c1c1488935007e0af403642e585ca053415e89349353011c28249a386ae1a7c236885307d9047e08f834f1345001e1e280070e65268e4d086a28fe709d434347b58c42205a21ec43d019d1e861dd83ec8dd30d5c3784465829a0ea636286fe848b11941f680070e7506be1e084c8823f26840d787b70f661e6c3da851d09622484479850109fe1394351859500d2018408f41af9342268c1b681af056a0b54351869f06b20d5c122827507521e3c3c8878b0f1a12dc37443a98d3e1e843f387e30ee6063c25b84e3051e1a1c236805d0b860ea23d0c7a100ce0a3c0c787fb0fe6246e28e88f28f431ddc22e87748f071bec0a6445d896214742ca859708c21b5437f814d01de14020d7c1af0f6e1ecc3da851d09622484265850109fe139435185950b2e03d4020811f823e033c22e822d087b1bd441341af835e10f43c787910f161e0c3c68275096e1a8c1ac83570dd3147434384cb0a0213fc2e185c50b2a010422e8828887b0afc3cf87a30f42147425889210a021a8c0658357048906be4d186a30d3e0d641ab824504ea06bc3c787910f161e3425b84e30a3a13fc272868708da1324265839f007e0ea62e28828848b1e7c3d187a10a3a12c427184cb0b2e1404272846d01ea010404f88270dd201aa0d7c6a306ae0d6434f8275035e1f9c3fd87f3096e138c28e868709fe11b42ca83a90c2610f44138713084106be13a86a306ae0d642f7818f05160c041848307072a0e4c09f8245038606bc159808b1352246c3f149a9934e1fc425884e4934f165c44c852d1075) (ReplayFast.packedGroup 6 0x1f143c1c4eb14b10bbe13a858f0fa20afc1a8830305de0a3417482e711221a841bc80f50246089c3c142ef857e1f4418189db101209d41468a2f00b61fb427588b682f3209c38886f513a60afc13a84af13ca1b6434386bd140209d41448061038a03440bc82ee876f15fc4f28a5110820eda542c4eb0a7e2872541c6a306a21f34540c6ab102129fe32686a094fb14d453dc30f0d1929e649680910d9d1d861ab83590d8e270c3b086310ca529de02f87a694eb1354539c3ad089e0f7a538c51314961372537c56f0f4529b628d88f494d7171c3204a6989621322533c3e914b529960a480fd0b2d298e02d84dc9447152426c47838f06053a0bdc17b1445285636b8717061609d450a4a618c661fea52fc6330f2128be15e88d6942b214450a8a2e94bb0f6426d4a5b8972138a52bc6330ef1295632681e30dae1c5a517c2ed030e078a515c6331009287e04588fe943712bc2714a0f874e0fb2370c3030dc1047e08f850e8f1b1aec523405f80be1e343c782bf143613e450f87e5141e0d641ab8a08943f130415f84f9145d1e363c689f9857e1e4a3c6c05f143e1e3427c8a2b0d4622442ba89750616246429989f8943f287c02f46458bc61cfc30f44718eae191220dc6bd0d9e209c35b864b083611c21d4c5970b2a04640a684910751290e1a8830305711bee249890701f2166202fc05f0ff912361ec84f680bf017c408418b8c9e26f202fc05f0f25047e09a851680bf047c02f856f0316123437d4a198b2e2704509c14d0f071b5437f46fb8d460d4415f835706b21e0c50c86fb0daa1bfc0a685990886165a37dc69f08da22640a686fb0dc6012a246ca5d091a161a503c5f70022290a246c549057e1a8c34f8275140e0d442a482bf11c6274c04e8a470d7a284c52d84f70bee123426a83b113b1284e2a482bf11c6274c1a8835706b209d452a83d90c27295c26e42e5811a1aec25c8687074e138a0c5c56f0d460d4402f84c104ea047c5098a5f0316298425b86870c26138c272818f05c9062e15f818a94bf0afc35183510d3e047c4e988e314ba298452f8a5b0bee0044521851f1385297e26083f714bd29863e386a90fed297e351835904ea12dc34384e30c26170c4d14a5d857e238c4e9869f14be1a8a509c2bf0d3e1a8c13a85490a26284c4e988e314b2297452fc64b06ae0d644ce8a47149e165252ec6a306a2027452584dd057e238c4e9835706b21a7c13a84f707b22954503c46d113213a404f8a0694ab00cc3af8a55101226f43294a55857e1aa43e586990602276a525c10300aa0212509c2bf1426062e4e9869f0c961a8c1a8835706b2062a509c2bf0d460d441ab83590d3e09d452589d314b213bc52d85f70f0628645098a55091a1bec2ca86db088e11b41fd47838d460d441ab835904ea0c244d387830519295635e814d091a16620c5c18b0daa269c37f8a5494b71f0c35487de94b3152426c8a5780b6281e47a828c934f09d452b488f90ba1a6202fc05f0ff91ba647a86d984ea0a3417482e700c2048c44743b786ae0d6452386e9076e1b7c35e80050e7212bc27384c9077a0fb20c5c6a306ae0d6434f864b0daa1bfc1a8827514aa1e0c184828c80bf047c503856f0f261a8c1a8835706b21a7c4d382bd00be1fbc3e289d30d521fb432588e3149e209a02fc5310a5a019c15e86a306ae0d6434f827513a60a3c0c7818700be1b5c327818b0db1269e351835106ae0d6434f8275134e1fbc3e282bf0d521fb432586d50dfe274c52a8a57861225b252ac14d133a16624d3c5310d460d441ab835913a6269a528ca47149f112c35e42ef83c60bba503c275023e293c2b786a306b20d5c1a88a070f321e2c3c382c100ce1aa43cb89e5051a1654183899c940f1a8c1a8835706b20af452887ef0f8a274c35487ed11c6281a528c6a306ae0d645284a53830e0a3a528c9c100bd238e13a830911c5017e03382bd04ea274c147818700bd293e3c9856f0fd21a8c1a8835706b2274c4d38a4d857e2792525c7810ede1aa43bf4a49861a081c17349b98c9a26e2523c35906ae209a522c48907d60ffa521c46108da0ffa08fc11f0f4d29062fc85de947f07dc30d4a3d8d460d5c1ac868d0b2a27041868445107528e617382eb04fa0342510c4ef143926fe22684aa823f26fc08f8a39057e28824b4c52f12d128864df811f144228e63c7878d94721e32510c9bf023e288450dca1b0fe20c2c13a891914770ba427d86a294370c2c49a818704ea0a344da89db0fe20d5c1ac8919089614ac35e86d7104e1c5c3ab857b1416286c4e288870c81288608f8a1f943e28e451047839382165c36d80f50f05287e51c8a1e821b04340624a398a42246251bc1250236029a51ac1270adb15b44134a1582422852505c041008a0bb43438225144526fe50584f9023e26fc3c782bf145d28ce13a8919089626d44b78a318a761b143a54a2f861609d448c896d145b112c29d874d136a00924dfc9bf111927e613a893505ce1a8410589f8935726ac0364a2184ea0c2c48c897505d21a8c2998575142926fe5108792812314cc4df404b89d2138c025809094570d441ab835904ea0c2c515891912ea24d41468533041601742b786bd0d8a1b3c36b869f104e1be437787570da2192c068864105da06240f14a2b861624644ba89350a66082c512c6bd144a))) (q (q (ReplayFast.packedGroup 6 0x282c53b82e3017e1a2417283450d5a0c2c1a7848f142a1a52247c3ff017e123c3c643ff817e276c3c18a0b14ee0b8c05f868905ca0d14356834f07fe007c3e183450ee60b540b18399018a085c087834a87ff0b8c34483ff06891e0e05f830b04ea28bc3c142e585ca02fc4edc35706b2106e20d8a0887ff29dc50586ad0952246428d85bf02c6006c1ff448f861609d451742e5817e282c53b82e5091d1a564ed8778857b0c2c13a858f057a28a42758753136a0a343ec89df0ec228ca172c35105ca1f1427684eb08d61dba172c30b069e198413a858f0d5a0b9434a82bf09da13ac4e9877113be246414689a710ab1d8451642e584ea163c15e89d313be246447188510d3e28b40c382e488d70af41ab835913a62464471844b0fb600442fb88550d3e11ac48c844b13a6270a42aca071075123e1a8848f0f990ffe35684a90bf210541eb867f04d200b40b083ff0b7d123e5058a770d5a02fc1858351069e21543c6848f13b70afc4ed478d817e0ffc18582bd0f1a28a64ed87e68f1b09d43c64855941629dc35680bf069e1e0c34a87c3857e1f0a3c6ca2905191e0e53b8a0b057a02fc18582750b1e21444da828d030a016c5208783057a1f544ef869f123228cc503883687ff146c48c40bf86a2282c330827514ee02fc526830110aa1f4c15f828b051a061c02d83ff0fde235c030878109e2058c16a801f0fc202ec257808b11fe139c2bf83e90f190ffe4e982bf09da1e0447183fe93471564348457b8af61a7a1ffc35106ae0d6427587e10bee00441ff83eb0dbe00cc386871d04aa1cd21ffc3ff07fa11844d140bf941629dc05f8351069e09d417182bf149a0c0446b88550fa61e043568a1582c60b541cc82170696044c08785bf018a12a400f4857894e16fa42ac35110fe155c42e87cc891f1f2c24787788dff12c4280458d80a6021205fc351141629dc05f858d0dfe22bc15f827510aa0a3237fc2bf06a20d5c1ac834f06020c2418386ff031e215c13a828f10ab016c0e485770ff11bfe18082bf0cc2163c42b880b14be027400d88550fc217dc008846b0daa00cc37f871d02a209540548289133102fe1a88a0b14ee295405f858d8fde1cc43e240bf86a20d3c5058a7705c6285445787d30d5a2a043c0816305aa0e6410b834b0aaa01fc2df85b9039202fc25080970b192a0615f8275051a0a2c34f805b030e072417287f8915f1a9c4574a1586a20d3c50a885714bf1f4c3c086ad091d285615f8275051a0a2c34f805b030e0b9450a4a5984d219ea42ac4a910a90b9625b84e509c60b942368a4690af1a9c42b4a5586022936526881087471a9c1d14a51836609540e14a4d8d4e1a4a34bc6a70d2d285626c85530a7e1fe2505c0150f2508160b9820503c5280e2f487908ddf05d40c944fb94be1e5a1d3ca310af6270a00ac01514ee0e9c505830b04ea0afc48c863b05161ba44d386390c46061c27d82e714aa1a8227dc9a704ea0c2c3678a150dde13ec5014a0b861609d42c782bf13b6274c48c89a708961b5c3ab864113be2806173860d0d41277e48c844b057e269c1ac8357138615ec5048a2c874f00541d3830b057e276c4e989190d461a7c4d3844b13861b5c32787570c81032e1ab835913a62934504852701950e9e15f83a6936314e429b89c2916f022c27248378a5214ac4e145cb8c0e177a1d3c6a3106e12dc1d3441b8a4e24621d3c851030e26d4319869f0c96291c38888f906ae0d6413a830b051a1a1c48c85cb074e269c29486631416106a41bc69f0c9623e41ab835910a2061c4da8a4704ea0c2c1468919134e277a3e1c27506160a3402d87839232146c26c4761896e2464271869f01fa14a41f5876085df11cc25641c98a7e13620bcc8f9101900563c98a77002a072415f817905dd07260e488108e97019c46246e986ae29fa34ac773091f058c16a8394876f04242df41c98e6229da00aca77002a0afc0e482ef902e29443e941c9857e0bbc45b4015891e1ba40e48811002a29da1d1c5430d21005615f82750aca0fdc2c785770d2a12bc3438015031e18d42e185c50f05005615f8275095e1a1c4f2857707460afc4e983b7002a1c7e32486a0802b15dc2bf8581057e274c2f983b70d42193400a43a3895e019c35c84cd0746111c1e2853d0e3e1d2a34ac2bf106e1a543f187e70a861f0a4d1c44113851a5627585530b6a128c42e8694906f20dc46387e2906f13ac2a98a1c839320dc40b41c58392071410f8254906f15dc46387f68f8726c44ed46e9891e1ba4408478384ea26d44f2828f106e1b3a374c3f704ea21c43f486a306b212bc2718687074e268a247ca770f062a043588179857e22dc5418179136a1f0c50088910d421dbc13a85770f8e150c24787c513ca1ba23e1c3510ede09d42bb83b70f8e1f14247c4ed14b105e654182bf136a238c0bc85f306a21f0c008846b091d2a0e15f82750fa20d4418189b511be0a3417482e711221a840c38123008203c411380330daa209c35d87170df2078c4e280d0916f0afc45b87cd14a30d4450048b793921f42235c46108d60ffa247c9c3091e11244ec478394ee2a0c54086b1057e0bbe1778783116e05e650087cc802b1b7c00a8178916f0afc4e9835104ea15dc1db88b70f8d1e0e2bb878294030c0c4db4783857a09d43fa85430f061fa447a8a2e916f) (ReplayFast.packedGroup 6 0x3ae17e813301d52ea61b3803a974f0c9c192802c974b1a645d1c33317430cc40164b9f8d260cc44a04adf8d4e2b7a57fc20d15fd2e7632a8b9b8cae00ea5ccc6190c3e08ec32a803a972f20142f78792972b083418f4b938a96151c0164b918102213c14f82bd171f08640898348971b15bc257852f11de25d42cb88db13821a8c08e822d14252e2e311880c9713136426e84eb07bd2e1e2a8855500592e162a385169707187c30c823b03ed10c6006843103f12e06216802d0a8a2dfe06c851296bb04c45ae4b7d821205925bdc13b16f10fee2f683bf07f52de6099851296ef07b430d4b538bfe2d4a5bac6210f492a0631187a88247140c27f812315012dce31087a896e317043434b6f8cea26fe23989be8127024c0074b6d8b5219ea5b5c47f113511a6351869f09fe08b423488d496d31f445b3c6330f952d963dc818f0f092d8e013856296c31efc5afc6330f712d7602b80e892d325a43f285270fe120ce259818910652d6e1a385190a1e041c22b856296b3043c1a64b578472186a5aac01903bd2d4e00c81dc847f08fc01d47b58f6a202a05fc281017d00560df801491af0b0446b405f8502017a32dc1030059196632c80390cb502fe0df80be94170a045054af588462bd2122c3a5048926662fb899894130b4c504417b840e05ea4f6c23713d92b1e0bf8ac688eb104423a841496a318cc4074b4f8c661f423dac7b510292aee02b8aba969b27d43f74b4b8352178a5a4c3b10bc92d1e004819f12792d1635a869096871a342cb820d1683047407b4b3f8ad614842ca405d80ba0a3a59ec73f05ed2cee2b788f8810b002404248878ae6221a59cc00b01d12cde0408b3585ba0a7a599c17f03552cc604084dc84a70de41be822104a52cbe004817d12792cb619486989657002c0424b2986aa2232593c44b088a166a513c573144d2c9601f828c835b077c0ee817d03592c8e07c8378922713b44894b218aca1a7a58fc52b0a521af258ec00901d12c6e3518b19824a139258bc34f0d412c5629b844911f92c4e18c8b118a721a32587c537077a1322506c9d3078911be2378a0c961b067c1504b0b810e0a82584c31706ed2c1e324891e960b10d42874b03849e0df2580c65d0c35229616088d700ce2292450c6a911412bfe104837695fb039c17e497d863a25f41494afb89fe182c34f47458e8a125a57cc3010525294e0738516836309240d881c68d8309dc529427f8d8209fa57bc08109b10eae20983ab08292bd61e8861909020eba579c35d15e2040c4164af1859a0a72577c32f05ed2bb608888cb15d7002c0434ae985362b9e195832d00592b962b7869f09c611b41f64ae3844229fa570c68d0c720c3c36744bf85f20bfc0898213005912f625e84be84f709ec3434adf8d221564282c3310d2510f628284ff024203cc21e4add8df2033a244c4a909d616d207bc0910b2a165c24480f71075164e2c9837895b71a84448811d0446209a56cc4a90d5a16fa56bc0250eb21902560c5d10ec1215642a8512892312442968ac095ab0524298859695a7043c0424a5b873a296a568c113020e0bea567c5770d3d2b362778084817b13bc05e4acb889e10da564c10501d12b1e10881f6958b0b341c94ac38672297a352c58106aa1a92560c56f0b292afe0c48277051d2af616982b2957704c404d4ab98aee23e255bc31103220a4a55ac4b70ace138a4bcc979081909f613e82e6956715f43514063863a018c149494b837a08fc4a54ab1872a0e4433886ae893312dc24c45c3876a170c2ec44998aee1392230c46109312abe1aa883a955b15dc3514aab896e159c2724aa98a5e23f2553c4af0d0d2a96297868c9547143c550c4830c31047608d811d0d452a7e0ad85b6843f0b3c14f41778452087a0b8c17702e20a2a10fc21f06ed2a7622f849895370cbc1504a998a4e1a3254bc4b10a4e132a028c06100a12a56189814906f12a4e29788d8952307cc17f4a8f8e0e064a546c31506ed2a2e0fc82fc93c70c4c4f143eb8afe0fac2714a8986022a1e28d868c9507193c36d4a818082033a52fc6a90d2529562b586a30e4b14041a780c705f10c8619086c50e4922f635488bc94231b6451845718ae2284218fc6c50e4a0c7a526c32305ed25c61ac8970948312c42654a3381fe0de407c80f511e503fe07f80fb11e528be47a8376945b19941b9859a945306244fe4a158afe221a504c1b906c60aca503c19106220a2a4efc1f30c35276e263828e93a71a1c2e784c8919b0a3c2eb84ce8257170c2e286b6818b0314060812b02d122d6034883187820eec418485588f6145a427c08105390d0619f834100591f563498691067e0d0442747c38d261a442ef811311690fd619888cc87570eac1fa478d85f2084c17f4783825216da3b8c24f0be619923b0c68305151a560978164891f171413b868688d70b6c455441b89720fa427343ff80ba0e9e13c828c85cb136426d811310f90af64cd88488197176c22c40bf817e282c3308a7705ca0ffc20d858f13a6277c06582bd074d106e1718689068a1ab41ab83590cc211ac20d83a7857e24644d3827506160a344e9858f091e0e9c27687d5145a277c3b043a7891e2464185844b057e269c13a828d13a6163c3b883a710a9123e27884eb0ee511ae4e9858f08d612a42fc86750c8e277c34f43ff87fe)) (q (ReplayFast.packedGroup 6 0x32e629f88c8996f143c61e8037087132d63f38c0311f924ee63c868d0c5224ea659c80f0c922032658c7a7102232be46c87cc95170d9c5454cad91fa2ff2655c1ed0c3d32a6242803a994b17ec2ff83de992718bc328883a83f707ec6498ca4994f039c0074ca583f632861d88ca099472d5c0f6861b0c3e10cc32e4ca18a36327e47e87e8993b04dc01d45058a0a20fa64dc4830b15326647e879e992f15140164c958faa30c435a4c878222321a5f2c7bd17ca1f02649c53f184d324653b87ba991f29dc646c7b3185a1322645c183001d1e7e3d98a0b0f3d32263d389190f75321e08982a0990b0b4414f4c8396c21f02640c2130c3d31fe1b2803a98fb01640074c7b86160c143ce4c798f7221e43e54c7790920a7263ac84915e12986530880298e723f43f74b7995ce0a820fdcc4b03f62d5c5bc898d931a00ea17acc6d05ea0f7261ec50f0a2629cc6268c3c85eb00ac5c141fb83f60bd46258382989f003c01d847b14a52ec6529800e8707211c631850e85eb0bd45d88c4f05ea0e0c2ed83db057a0d3c63842bd859a0af414d4c718f4e203440887bb04ea0c2c5004c6f8d1a14bc4a8438385ea0d3c436850f069e10e42398c6d08120e0a636c44f075a0f72635c84905410bd662582f498b71f0450587ac85eb0bd462d836a98d31f3c633c6230fa10bd601b843905e9314613a830305d12f9e5408a0b17cd313e62881fb17e2039c6318c4e98cb1acc33d860098c70eb40074b6596ca1e6a630c2cd0ea13146628834f10da2dec62f84d9081229cc2874c5f989a2fc262ecbc91019316e01c84390a1d316602b809a98af307c62ac40708a612aa629cac90d3131461a38c4f9896143a626c0551819312e1a7886c87cb101c22983e4988f114c33d423d805200ac1a441fb847a07ec5bd8ba884e3066c10d423d83f62dec01d8239113608f42ed8182847b2d5c11e8035188e10241384c4982c200b2138c00904e1311e01a800d00120f7c01480e917e1310e314880c84e313646068bf0847b07ec00682711886176c11e803b01ca04ec2888439085a07d41ee861b0bf2197211ec23d188b07bc0c14c4384e207ec1a38c4302762ea2621c51101ca2ea2620cc0f101d09c60fd8c410bb609c421c8b57007604ec5ab8b7900752d5e1208b5684e309c4622813b1885311628880d9188700ec44d82390305310600683e3068e00a41384c338d5a19ea138c27105eb04ec099851084e3002417a41fb84e230cc0fd8409006e002442a8c0d09b130fe6188083033600b2606c10301d107ee01b82710072002461f85db181a11ec241861903f530364c68037007200240fdc85501d2009c0fd8c0c979f181c5d682d303062f3c0eb4c3f806e09c4006800907be00a40748854987b102426c48a984ea22a2619c271007200dc006834f18661094239847b07ba10241b58383982616d41c185b68dc31e4c3dd87cd0dc21e9a61dc29b05420b445be4c398182030c0848088986f12bc3f64c358c461ffa619c34f0a1e160c6094c31909230be166829a985b12bc3d94c0398061f9a17ac0e90a2d09c642a82f504e2176c6064c2b8bb218a43d4818f0f2909c61a7886d04e1301616d884e84e3301442a82f101be0bd400683b10bce143c212843308e60f7c20485ff184e16d43568271185306146124c27869e304a612c9370bb22012611cc1d102124363c9890d100930861368c1f8d6619ea60ec7fd0fd2306e3d38b8d921e2e3260cc29b05420b440434c178ade200a60ac56f0ff930462b78800919f233c3be4c0f8c42203249bc9371009301660285db182211ec6078516982330142ed8c10982722343fe4c118a26303e17a8c0d855a060a602c85505e230342198c04981b215417886990f69302e34c869106521ad2604c1b70305301e2b787fa980b1a643b24c038a5e1fea600c29b05420b740434bff8b8217625fec7e70fd618843f64a8195021eaa3dac9330ecb1d943da4bfb8f562dd65ba87a897f30ccc0164bf7805a10b430c434b805200ac1a548578d5a215a5fac25f17e70d8c1cc4833909a2104267883309912fc642a84390a2d2fbe26e805b05192fb633d8675045e083c2fd826c97d70f24207844d075d2ee6016884917712fa60f5861e918312a446040cd83420a8a064c0c9019926de16289b697cf1ef45f2c6230f7d2f8e072803a97c30b541594bdf87a617725eec01d03ad2f6e38e825297b3052c18a863304a52f5e2d1859f09a92f5604b82b297a70d7417c4bd18b46168433d4a05828a28125e7c26503f52f3638386d297970c0442c4bc98c5220125e3c43517052a762f9879287fb0ff454e8400978b18cc4084bc3805a0f6c26a493d927a021c01381aa978313b45c384d8977f067c14f4bbd834e178a5ddc01f018202ec2d984f2970316145c04a838ca22a0a273c4af09cd2ee603e829c921f15bc297868d121e2232281c5270a0509c601c802d176e09c410d4bb78ce2086a424c33710912a36289850f01be10b40164a4f862a2a341bc88d904122b6c07c8a4e92ff0cc44bf4bb58efa0b1c3e746958b7e1a542da4bb38d261a442ad8340963f065c14d48378dd22c7c41b864b0af520de1ac863b106e1b6c5704b1f8dd218ec35188910afa1b6c4138b1f15c107c60f8803a97631a641bf8690975f0d441734bad836e181a5d5c66f0b71) (ReplayFast.packedGroup 6 0x4bc2ed81fb0c0e05a41ed8a1f197a12b405984d109da24fc2d28b5b007530ee15d8a4e96b720942868115005a079c12c821a927f1ac428985bb020224fa059c4d90b7e2df4059807501560acc5d6800e96030b3c14d4a9f869604bc2ed83b10812101c1ec85fd07ae2d6c618879f18b62a7c53b87b70a5e323a54fc5fd07ae176c61883d90f3e101c20483b1153e30ec2b28583095e2c0261dc40708122a7c1eb85db199a16dc0b0838f005a086c0f3898c96b7337c35885bf0b6a16142c18c3b0f3e12bc2b28b0191fe1334045805b0aca1a7c323861919ba143463e48b7934e28c20b4cc6d07ba0bd430c861f104a00a40048169006e19721a5cb01025e176c0fd88b719c2181c1698c8b0696315c5ad84330c321d9c2874c57806e00d462b865d0a26186c09c821313da0aca670c30107b217f41eb88490f3e29dc62d8aa50f6d22de580812f0bb622dc3038c8b0696287c65e8b5b96b62f76169803b0372282412f809517b932f650f858518ae144a645c849043e113c67348b7960204bc1ec85fd07ae21243cf83b1143e12bc266805b116d287e21985830a1d22de2578409080e2a7c2fe85db16b6002401d894b104a22dc06e851300b2159450f48b783f622dc2868b5d199a0e1415948b78a2601642b288b696b72d6c0f8800e96b7186c11f8c8a953f161454f4b01868a08f409785db197a33841ee8607043e339c087807b08660d241098b5b160133861d883d919bf304c66f83510f821edc48787b299bf1f143e98aa90f9132f61a2823d0d6204bc2ed8cbd07ba181c10f84d119ce043c0408433095a1a5265ec3450bb607ec2048407199a16fc2c2858302160d2434a8213190a0b4430d80ab047e0aca65cc2e702420342104c2090cc92c0e3e68b030f25078e17682e9044a078a61ec3150f5d1b7608286dc97d303a4014810107ba102420385b696c30374007478387260e5c16f8956831b133407e84c8825f04bc65e818d16c200dc08f8439085a29cc34c885d0812101c34886b50b0a1e0c2894b61825e32f45b08be919721a643488c3d0b4615940e48ce7021e10b401682131216186a65ccb61025e32f41f18347005200ac28b8ce101d12fa65b0812f197a06343008be907aa32de348888f0d693186029800e97d332f46724b61825e32f465b8565031a2d3e659869e958b25543f345158a5e1ff20b4c0e903e2120c28a412f825e32e40b48585198e144c20484070f0505a60c68ac5025e05a42b285830c02102401d8cb9104a0d1c01d84d9121628fe412842d19ba186c0f38cea904b186411d861e82d304bc65c850f187a0d1a097cac5031a07ec5a7816917d200dc01a8139025e19745b08a3f10221abc2b2861b0426083c1cb8824947f00d451f4b618aca279c30d89ed10222af4412c6a3104a27245b04be9831a2b140b487670b1610cc30c4b5b83ce003c0da81828ebb06e41214169831a2b145a7860116b60f542048be90a36134c5c981690eba20420b4c1a1043d02f605e80c105be05a262bc0350cba03625f4c50f0866136461e8cdf16bf00d432e475d97d21d745af4be98f7e24643d54b4f831a180a562c18d0ec9288e0d0829a927f1ac42dd812902c920966658b4f0fa5185e41287fa84e311f421c418d83f609c465e818d194a17fc014844f07c2331c28b8ce70d32234c43b805719ae24fa0c6c18d0c0a10241388cbd0d22264434c866718ae0f545118341021e0d0c109861a84e306340fd8be904e2115c46484d3172632e465282691922212430b86671589185e64889e718c109c65f4818d19c6047c216834714e632942048ce90cd6185c6778c9104e21362677c15b15b109c6041807b109200b4138800e99d30634671811f14e610242168ca5068e03642898ce909b1338e0c68cef194a17fc014802b089e338c6634cf186160bb2624ca59189133760f8861a98af0d1c30c4be9831a315c22b88c909a62e4c65c83df194a101c6788cdd17d2142c30b8c9119f2003c04c805899f3066c0c182a7053d2fa65f4800f01c6146409c805899bb1acc66e4cf18d662e7466ec7630cf5315e0c68cf1194a17fc014802b089e0f84663851719ce047c43b8009173a18740fb84d9007209845e88c5681b303640718cdc99e30634302840919ca0f5426c8cef19e2191c3338b21199a33de6798cf5923e1eea679c8ef0f9133c666f8ce98b0a33a46484cef831a18142048ce509b2339c21983d51736186c0f88ceb19db079c01d4ceb805a01e603c800e99d3020c03d8cdd99ba00b2673c50f026a145a672c3e3068e00a4015850f19c7145c43b8ce180122e0a66fc5130cb6015466ec9e7001d336e3dd8c1519b327243e6487f8ffe3304446418d999e32f443f8ccf197a32dc66c84090bfe179c65e818d17e2288c09ac135189906362b28cbd07620f8c1a3843b0a2e04d42c5845b0d4626446608ccb17fe1fa43c987bb0ffa1f340c68ad5138533666678cbd196e07ec53983df07c2145c014869911a621dc5ae893f00aa335e30282cf043e07341594cd58d5a098c48b4cd39216090a668c6a31982332c3148810999f2014621cc431021333620484070b6932de2878cb7068d332e3dc83510f9533263c987bb017e1e9a663ca7307be331622b850e99871f041a887d299831ef41a887ce997f063c3d64cbd8a92232265dc2630cf5)))) (q (q (ReplayFast.packedGroup 6 0x47c06f802d07b62eb46228c8d8b061b7263dc50f0a26113c633c0df0059317e5d68b989763181c1ec83d7153e181c28980df005a07a417b83250d6233346114383815e0e0c21f8bb0905f20bc0164c5987ea1a6a614c1e905ee0cc43b24b9983d2060a585c31518cd294e65f879892bb074c12148178d5a262a14ac8170fd908c6452877a83ef07d417f41cf815e07ec11881cf08ae134c5c981ef95ce25745bc41cf815e08c40e7840909a207bc5398a5303ee0a52372c32318090a563028295032e003a14ac605166a13da0fbc231039e102405784d103de29cc52981fb116e07dc66b41ef8bb60f6c5bc41cf8462136403d800f015e08c40fd88a315ee1364041807b18b22c2c5cc844f0a1e2e144ab83d5003a181408f84531852065c0f7848303ee073c372829b03aa31920e7c60506460a5463281cf05652c2e2ed83db113e2b9c5854c29985231ea62cc231015e07ec26c8c5900f62bdc6468c5f14e6181400e8cc7023e160c00781ef832e00ec0f781b504c20bdc14a81d698bf136403d808318bd323662c807b010631ee3008c5f87aa2e6262cc07b010630a61ed8b9995ce00b4585c2f7119307a40074231815e07ec11884571192232c57382f901ce317a3dac2a101720a6a1f2ca5318e10f8e29787ea8463323405783e507c207ec62c85e717321ed42ff83b114a60f8c0078933005600a46148b0b114624cc64a86b3076231ec64c803b188a2654118867a993324cc01c8c210c8e204431488ef0ffd325601b80350cbe308263dccb510152e6664680af03f631641d885e7192a1ed45cc8c29015e07ec62c8c9514a6143c2c18c7a8f6b02bc0fd8c59191a228c52987b5001d325607285850a213116622803a991f242c30c4c8d815e228c1d886dd015e07ec62c8a530bb6143c2c1858518f7003c639c03b03de06ec0c14b0b864611ac5854c719266003a631c619104a197262fc5db07ae2b9c17c80df18313166227834715ce176c17b82f916f2039c32d81e918c507de0fb809a8b1300e42c44be9806e313248ac825069624523a7c8050f261f343a787a697bb28ac4074a6194c22002551c12f0fd1205e40b852f100104be28a8810815f04bc2ed80af1546152446585fd0bf2150c2a4851b0762323c2a1845719292a8e0578457025e176c55185f90bf6232c269851b0a7e2f745f44c3d8ae203da5f4cc3d17d21b8261ec7c10fa626b44014be992060a82551c0af0a3604bc2ed81fb1546232c3038b930a7e1abc5f482651022240c169839297d320444818b010dc12a8e22b851b0bb60ec41ec85fd18e632646468879186223f43e246e18d1a31ec3cd88d90f5d05a663d8c3d0f3502be0b4812f015e1a4434c8be90dc20f6c1a0885d0d6a17ec64846e18dc231b45518bf19322336a5f4c169015e1a4435386ab17cf32cc467cc570d4105a609780af0d321b8446785fb02d20f6c3dd869910ba0d0418087a70f9a315c13a8baf179f0784493861a919f1a4434c86e10c0e1a9c497844f06823242370c5fd07ae17e41a0885d080e315c37041f1941602ce48f879c815f04bc05785fb0166176c0f883db119e2f7466d48cf8bf613e42ed83db119e2e6e6648c70919f163c2608c31116e20343dd87930f9a315c3bd82c510220c1443c837915fe18bc0a28a30916f13b457b41f1876207c436ec8110fd22aa43fe41f1825e02bc2fc83dd08a607c436e86ad131615942c18cd500751b76636850f071f1594177cc570d450af622189d883032f9c62d40b196fa16e2057c1f1016604bc2ed8181071e2e6c1ed82ef05a60af462f84d90dba1abc27b80af012a02c45fa8bcf001d1b762768c5917e10af609781fb0bb602cc0f88181071e2e6c1ed82ef057a32cc27c8a09157a2fc40e78bad001e31340ff80dd09b200b4100821b06021a7c60a84c10b1e13b440887a70d1a112c3dd88b70582233a177ccb319ee1a7c2b286dd05de143a5cdcc6d154732cc590850e880f1efc50587aa88071ef450587a8871f181c0c0c1f1016604bc2ed83b10812101c1ec85fd07ae19645518c310f3e316c47e852f19661a7c2b28181071b29dc3db4181880e100c20481fb0302333428885b7090a2fa4080838d07160e3c01d8057005a0acc11b821a8303101c2048439007211ec66685b702c2058c1c6838b071e00b410d81ff0012060404d82b295471ac466f85b5153f15945a74a3f93b21dea2d0c7c10f6e14bc3d941f1816607c20fbc139026214420f8c0370872047a059c12f03e20d2c1ed80b30bb607ec55181f71736186c66e8ce10b16144a0fbc34b0b421ab45cd861b19ba338428981f714b2084c13485a9072d07de0fb8ceb04c62f4426c45a186962e6c30d8cdd19c2144c2d084d9147e00ea2d0c5a30b422a7a670cb6119da227a65ec0dd0a252a8e09781f106960f6c05985fb0bb60bd462a8aa317bb30c46484aa385ea1acc49f8a9f97da186a49fc64719ed0bd62c2851301b204a433386690b7507c609780b30bf231b417a86190c3e195408f81f08dbb1ac449f84ed0b690d2e2198aa282a7079c12d821a81670d2c09785db03f62a7c303816901660b4c1ed8bdd0d5e2ac41c9825f04ca00b436e815310aa00ea5eec607143e32f45ee800f175a07c40c140b38166336a550c4331541322e2b787b698af1f345adc3510f7502ce3588a9f0696) (q (ReplayFast.packedGroup 6 0x20e642385e30a1e144c06f8839034e067c43bc02d0852003a41cc73f069a0bdc1a7882f934a1f343d38a4f10211c6608e8c92869b08641a646738a82151401685fb001619cc5d386dd8bc60d740d38b3c8ce7002c2a0854507fa00b22cec21905f50ff628d85e3034e32c20fdc8490435073e01d80e50a3102be3468a8116161ea446c87ce801702bc650800a815f002c2a481fb039e167430083cb015e1b743b241ff8ce632aa0e7c00b0a92167429f8b9309a6115c28d83b10bce07fc0e783fd126e204449d88050c5217643e7818511b22de43d343fd875a208c655893e839f002c2a4859d08ae07ec1d885e7015e073c65283fd0dbb2e4c0f686dc83ff002c2a4859d0a7e2e4c0ff851b03f620bc1d683cb0a32181441c8811100a18a43ff856f0e32223241cc269106a24bc1098782905f002c5c9845703f602bc5d382f905ee039c464459d8016152428d81fb07a602bc2ce881112060bda36ecb930c3e19ce285878c8b3f09a45d3821a8b3b0f4c5c9845703d2329c25f43e3974e0bea12ec7fb107220020ffc00b105e1674339851b076232b4005825d0aca07ec2cf82ef0ce61674005825d0a8616240fd845707c600341e6859f03fe176c41f885d04360994303459f907e14243c6459d8016097441f850903f615943c683e193220bba12ec82f04ba0ec436e425d84ba19cc54f425d8016115c2a2802d0b3a167c1f0825d0b5219ea417c673001615241f183d3199d1c664088a530d1919ce1f188230b53191c59043e38016142422b81fb097e02ba1f0c5830b0a00ea0e0c3e30ffd002e0e083ad0016143a118cbab0b6d074635683970ce616ea005c1c1075a002c11881d10a2e047c62941fd8f961f3c31087d083a307041d68231069607ec0e8876503f6070411883ad023e0d2c28b800b159221dc08081d103fa159466841fd87c22ac40fe85ff059a32421f0c6ad0b060e5c153c263007507f6302826b05a60e420e8c00d00160eb428b8877004e07f4080811f15920ec41e683d3054e159432c8607191a00ec177825f0722074412142a787a6003400583ad0a2e21dc01381fd0202047c56483b1191a00ec1c78263072e0e4433382a7048508c611881c1075a16a428b80df07c20f2438c86008ebb1a641e78ba08e3319840e083ad0a2e037c11883e111460d2c08f83b10bce16a421d83c90c0a06fc3ae830106521c6456f858a8e33159422d85830e311d7634c82308b5307041d6851701be20bc11843e187a220ba12cc6af0f0508c611881c1075a0d2c3b281c1075a0d2c11886590a2e037c08f81fb07620f341e983d10c0e3234016803b04b207943ae423183820eb41a5811f0a2e0f8406f81fb0b520bcc66783010ce2199c00583b1079a0f4c2fd83d1191a2b9c01d808904860a9c3d382b1177608c22d4cccf0762176c1e983d1191a00b401d81e5176d0f860e083ad0a2e047c1f080df03f624342d483c9005a2b9c17b81e5041e2ec401d45a98aca07ec3028c1f007609842d482f715ce114c48b490d83820eb428b811f06960f841d885e712ba24340e083ad0a2e047c1f080df0aca181460f803b18aa098448b4c298c52300a60fc3b1191a2ec41e7826700592ec623b84830cf524360e083ad0a2e047c1a583e10aca0ec42f38583007624344aec5ff07f924360e083ad0a2e037c0fd860504c216a413081b919a516a60f2823b188e00b21f0c0df03f60ec42ed83cd07a617ec1e8802d191a00ec0f2825d04360c04573858b003e159434f86470f4e19ec1218bd10b520a9c15880c3046308c43f4434b823e0d2c412803a874f242c5fb427187c20e9a0e0c271038202bc0fd890d0aca2574647499598c6257628682f8921b09c40e080af03f60e9c22783e18a1a07dc1d3850d05fe0f840f68139001e00b4087805887c30e9c28682ff03e6313a1d3c51707070bcc30f4271838202bc54681ed0a260394287843303f60bdc4238219001e264c4ca803a838309c43308383038202bc0e781fb0762179c4868565087e145c08f895d074e06fc2ff8ca507c210ec34c88d307ea0c041798adf0cce19c40da803b08b61c6649b86a3100a1764105869f0f4e08b4129c7fd0f9a0aec1aa86db10761c640a48252836b06d412143a78382073c2f383b1074d294e402869f0c5208b431f868b0fba30f43ff495d8382333a486c271015e0e0c0e081cf03f60ec42f38cc718f617fc0f482f706620ff649b88051856294c2ec43a7926e24343d3427183821d9434c81fb015e07041c18271087e047c28b87650cb2180c1798c0b0b0600ec0da895d18e509c66148c7a838302bc0e783b10bb60e0c0048bb10bf617e400f81c115be1a6418083310666227c636851705e6060c27982a7056230e43f482310f4d07062ed8383176217ec2fc80af039e07ec2f381c1087e145c08f827103d20bdc10b832518e611dc2418583183d09c606f83b1113e323463941c18cc205bc1d8850f18f610e4138820103d2116c23982f70602085c192867b0d66163c4d281c10d3e1e9c351822d101a1a8c40887db0f9a1a3453383550c5e1b7c41d86bf01fa0e9a0e0c80d134a1e4c3d388110fb61f342c0868d149e0d4c31786db10761d0c4be80f903820ff25d8c0af0706176c0e781fb1762302c34c833118f6160c2c28c729763176c1d88bb10bfa317c63d843f0a2e) (ReplayFast.packedGroup 6 0x15942c08c1510760ff421d865b0a250d3618287cd061e0c341a783590d3a270c04887fd0d5a0d321f2c6610b9a247c350869f11de1f341a7835706b230542bf86ad0d8e1ccc3a3834d0d1a146c22586311076118429c89770fd2004445b877a869b0c04186830f05360e5441d81a702c210ec0164145856a0b3416887cd18ae1dec48f830506f2051457f88910e3109c605285fb173507fe5d38bd2826f32cc35040cb9726144a052c00b014a032c2f1834d026e09c412c81ff107e1a64199802d085a0f920ffc219194607fc34c42718bf6199c4ee41378a0a1a42065c0a50016178c09b8cb304e206640d1883f0d22302c34c8333005a032c0078b21108d032e0e884290b4e032a138c0a50016178c1a6813719661964303873f04e206740be883f0d22302c34c86ab066609cc01684a308b2109458b872684e3178c1a681a904321a6434985430d6a1cfc0d4821915fa1d54138882b86c20d7c01d41378bf6002c05285e3069a1cfc56f8137033a05f441f86910d3219bc3338671066600b422c84250e4e0bc4289813b0b151c9e17f824317c504de052800b0bc604dc1a6c8a3034e20fa09bc00b014a178c56f85fb0352086439f813684e306a410c8b3c826f309c17b40af95ce0be2052c0af014a04dc6258aa118c610d4283842d04e2265209bc00b014a02bc2f18259026e31c4393842d086607d40ce861b151a00b432e8b5715a104de073834d108e14646518b57085a10cc016813700751c9e005800f04b310d41d786190902318a057c0a5153e02bc00585e3014a32cc58b82588b532e4c26e4259833e0d340d382590a26143c06f887684b32e4c1fe8b4f182e304449d86230fd61f3c48787fe815f02946598a9f162e02ba0e8c5130a1e037c214802c815f074405285a90e4e066405782ff05ee039c06f8301005a003c12c8810815f0d3405785130a32114425f425988522a1c28740af81be00b40fc82f3001e08bc214850f0a360ff412c80af102116a60e8800b0a13068c2f1434d81ce211c3c682f90a322e4c1fe811308a2158a0e8c0a503a2181c00585a90bc61cfc1a680e505fd0d362f1873f03a20bfc17b80df0a1214341a68ba708b211dc2518589007516a60e8800b0b5203942f1873f05fd16a6393800b014a181c41581a900121cfc17b82ff020a0d34016890d060206a40be873f0c0e19642d4803b04860e241c3882f10d924365c984dd159a1352436ccb310da305c34f486d8d1a31bc61a8294905f0ff41d345a98016126c21285a91726032a415c73f0432074417b47559056003a393c00b0bc516a624d842508b20ff461143a78b76102c2dc41d1869e0d7441740a583a202942fd800b0b52178c0d3856510da0d3c1d380df065a0be2339c2db177116a63aa85a90c3504de09b867283a3029400581d10bc6069c39380e5151a14642168369097d1c9e2ce835b007519ce088805883a302942ce835b0bf6002c0e885e285f7191c4f341d18e7e186c30f86470d420d3c216873f0076039417d851303a22b442b1459d8cae277a2b8cb5712c90ff62a08c9686b710cc32a861885f703942ce8b80857b292c17f411786ba2f82052c0a50bf217ec00585e7022e159417d88110f261f6c15e87fd07fa0dc215ec5650d3e191c35184c109f2163c29f85830b0a22dc26a84dd00761dec5e8805b059200441318a37057a02a217dc2810aca0b8c17d85830b0a20443c987db101a1fa401d84af043a2224587869f0d4623fc0928a830dce0d6c04e867311e61a3407d803f00d50d6e47f81250daa1c9c36f870d0ef60b24008835b0e6a2814125883a822f02942fc85fb0016179c2b2857110221e4c3ed880d0f4e1a7c351822d069e24343fe86d107fa045c1aa84d509ba162c3e684f7017211dc23d80b508b22e9c558490d8aca1a7c32386a3057e130427c858f0a7e160c2c284d509ba00ec2768bd100b61dec1318011118a28dc15e47498a7e13522b8c69f0d46203440887db0fd21e9c116864f095e23fc58781250ae219ce29c890c8ae323cc3468069063620ea17dc69f0d460bec116864f10221f6c3f487fd125a04bc4e5868d0b2e18c441d8143172914ee18d868c87fb1a8c34f822d0a362e4c346859704022d0217dc6a30d3e08b440a87dd0fd61ffc2978b42814b02941fe85f90bf6002c17d8371177a2e4a1b8c4d509ba020427b42fb90221e4c40687a7182a1ff415f86a30d3e0d3c32886d1024a15c41aa84e50a361f3434284d509ba2fbc27b80b9060202d455841d18a260bec10c8b92814b0ff4260800b09f214fc43084d509ba13b452585f90bf6016c2c785e710221e4c3ed877b0592004405280a9011e04fc15e832306ba074215ec011059220343e6814506e219cc54187490a76111c15e46738d421a7c1a983730afe1b7c386873486e31a3410683710d42224464943fd8ce60ff4611893b86460d741668af3105a0bdc455829d1562039c0d3819f010e02ac0fc8237846e0aca41cc02b16c50ff62fd800b107217ec339800b07f9245e6438c1887fb204428d868d0602308c35983fd0bc6067c48b81070ac6115449d82f7069e0d9c3508647184124ee4a18bec922f14642288ae70dbb2a2c17c46738ce617e42fd800b122e205c2538ba70dba319c289492f94b200b248bc6730bf6002c41c490d8c6220ea464c8891075))) (q (q (ReplayFast.packedGroup 6 0x125e0f681a104350b8652782a986a6169a0e3c0250d7a1d1c413849711e1016602b80591009028e5c98a8c80b3015c30282a90146071c02c854911a61a4400586990e9e135426e86a709de292c1708ad30a26215400480530b1616245bd8101837a0aca02cc10100ae181415480a3038e002c25287931022016453b87a70f76063c15f86a30ae20d3c3e68819062a298c149405990221ff400580590d3e191c49686a3069e1c643dd8c57147a0b34424851b1562266c4cb80a48ae31a8c1a781c7174e15c240cc51b17261a340f689628e332b9c2b844a58016015c34b86048203015c30282a9014615940808c14838f10b425283d50a8e11620b2c69d19ed02962898b05014a137406c8c0c820313ac29f8861091208c450f8b050cce1ab408081290016059466e84d700eb01d400740a38552015c30280a30f2620140e3800b10320e8c351834f01ce29dc3d087ba838f0fdc3308811038e10ec21684a5001611640a7851b0ffa24b434f86a313821c620e3c8110fd20fdc33085e7103e1f340e387fd025e24b434f86a3138218f438cc63f045a1c620e3c6ad0952071c2c28583105f1a7c01d86471975207e16289c90f761a8c1a7857106022b9c34687a71582063c0f8c1f10bb1206621684a50a9a11623d0c57112fe2fe23a7c3410d311d2653e89c28e6f2e9c4b2466b8a7229ea2b8c2f905ee037c40c40a3814614161d18c1486f71d240f6833106b615c45f182fc8457112c47e40a38e9e015c15486050f2620440518c14844327ec35082210452070a051c565038e1f3416280a2838f12a40a786ad103e191c33586550cae1a8401d834f02b60e5c54485ba829f002c3b540a38b1e0fdc2f3863f0fd22c4c2bf8581095e20bc35e85050dfa1cdc123835306f61a840a7822b038e028c05084cd0f42139a417c7e9078214dc64f481f89521ab452c802d02c220ba40cc1ed00591dae216854108b11da618c8b230d191d561fe8a8c8e9f015c4024749907e2a32396c42d08b1092e1258b088e4f0c745884719804a1af43a38827092e04742cc469789d61d22306c211166516a6297892d147a2e5434645a796262aba154c2a9101914162c088270d7a118629c80ff0d190aa615480570c0a201423086291022039c3514461900a0fdc3308629102226443e680e70d42224432884610fd218ac1d187fd0aea2a0c4138743092e18b441d89d50292166a230cbb30d4e3052073c991069e315c1978aef1106039c451883f0a92084448b434d8d5a058c46042a9901a015c15487930f4e20140c782bf0c5a002c23087e913221e9c3c982bf100a063c3a7834d0f7511862a484dd0d32016c57c434d8f9a0d3432784610d460d544de806906260a4a230c64f0d3a118451989bc88c304742ba83790ffa0c0434b434d8d3e2b7c60a430f825204040b242a99022203402b8bc883e3131c1494181858a0b1c3b440a580f6137202bc00b00ae0c3c2f18185014a06040d2819903462e0c41f842d111e1e9c3e688df0f7506060058057061e178c0c080a503e20db439882a90e7e187c216888f0a3620fc2a48201080e1e7c53b879b0f6e30b426588db0ade27d403483a885530ce423041f185520d3439f861b0c8e07c43dd434d8432067c1a0842d17050c3e02b830f069a0b3419c829b08c3069c41f869887cb1ecc48f87c4861f0c3c0c08057069a029409b8b4f069e159400583e50d320cf423081cd0bc5118655e8b5d0a250f96284883e816702cc3cd434d814a06045f3430f8302029402b8be7118e1aac201840714ee0c3659d87b685531a6412cc6930a861ad20c0c057014a0e8c5f841458ade1f2206ec5390a6e1b3a02cc4ef1031015e0a28057014a016406e4131812a003a06ec1810016037432382590bc618640d3819f085a00b4098800f19b201dc63a41318c8e159434e8c1304b2178c30c81a7033e10b41fe8131001d0376005869f0aca09642f181a7033e2e0c216802d001e03741f2418190222e2c4074145814a1eea098ccbd0059015e052805900ae05142fe87bb14ee2a143cf8c5b080e04c4257835706b2222431d86db13622b820a2c0a500ae1eec0988145102104c609882750f4d051600580a500b2015c30387bb069e051466c87a705a609d41858919069a146c16082590bc606140cc81cd0522003c159805b012a022c26e88ff0ee505162b282590f4e246428d85e30a1e144c0cc81a3085a003c06e802c82631e9c408830b061d015e05280590cb206045f28cb30d420d3c1a887a710222d3c3e68275061624642b2851b0016143c28980c705da07842f18199039a074c55e82430262015c01d842f001d0166005830d028a178c0d380a5033e2e0c216802d078e10d42fc800f0fd2037403b805901160aa404a89f511fe0a7427a87fd0aca042c089823087cb144c03b811300b20aa414e43c7810616a21a6c81f10a10c3e5e782e6861b02942fd84f90f7629dc2c788110f261e9c1858919017e0afc4da844b0d421a8c44889a714210bae185827505cd09c615f82c90ed505164088271014a17ec3c985e70bf21eec33085cd0fb620340a283e50c9e1944186868d089618c4306830f0d460bac2c080f310750c3e28d864f06b21a7452389c31506299c39685390a6a1d0c3f483c70ffa118445b8a3e861b0c04186830f05360a740d3834d0d46) (ReplayFast.packedGroup 6 0x65441340e7926e146c41f820103cd03662b285ff037e19842f380d90a92234c56f88a30d320c045d1843b101a1e9c3e6862d0d461a7c1a9864f04a5036649b81cf0aca1f6c40687e90c561a8c34f862d01ce191c328864f0f4e03640e8821b0ff9074635385830b0a1a6c01d8ba304c2129c33d41cf8a36153441f8201039d06d602b88050bce015c02c85ff0096057c0fd81b503a2234c34886a719b507463dd880d0fb624dc3f488f70c5618b41d187fd03a21e9c4508cda83a309d40c480d911d21a1a0dac5e700ae01642ff804b02be07ec42385130a1e1a4407286670ce21a641988ba305e60bc40e88425001e06d401d421b8a6220ec08e83550b321f34243821a83f724dc28d883f0a92080440281e78fb620343f4862b077e23dc06c84cf030a1e9c02d821e839f24dc40287db101a1fa431583bf11ee036426781850f4e016c5bc415f82be012c0e781e703f60f82118c2130d31086e135891c83f7002c351834f0f4210b422c866f0d21079e2838c8e839f057c025837b07c106563438a290bb1057e282804a829f031c62840a3907e153405141298f6e09d43d140a386820292025c057199e015c402804b03f6028c2f3869f0d4608b409488110f761ff44e4897114fa18fc048883b144a11b45228899014213a2094c04b01461a8c34f864700b20d3c0af8c5681c71e6c4e4879c80972044094814f03f6038c0518059037e198434f86a30c8e0d3c1168819001606543d387fd0f9a18fc048892d14f20c5415d83550d7a1b8c129871b08da2f6402541958bfe09ac0ca84d509ee0b7c5d38391016a13720cac42d170a116430e82f30cde1e0a0a7c0e300b217fc24b8b93039d04a607180a300b204a40ca88110a7e002c094858f098206fc33084f90d3e1a8c323834f045a135427681e70f4e1dec3e6863f058223642258a31029e25bc3428888832b125c0ca41fb80b217fc3ed41e784d61ab45d383970b6231220a7c315029d073e0058370832b00b400583c682bf0b4c13585ff02521ab41cc839302c2056c0b1802d125e007410c84a103ae06e401d40e38c12028c02b80590bfe198407187db100a1fa440887a70c7e1c9c34f86a3045a18f4367875b0ca60556236846307f5053e46c8355146200cc07c8bda82670a1c26640e39022038c051805700b217fc0a787db0fd21eec31f869f0d460d3c1168c5706b204cc09787fd01ee1a320a7c2810bfe1f643f387b90d4627241a78ccb02661fec4e585a8826704a413582d90d5a21241c94129894e053a071c059092e028c34f86a30c8e0d3c40f871881b30efc41940cb899e132403488e6814b068458040a380ae201462180a50016159406580a31021032e5c980cb0a1e10b432d84dc8147028c05280e301b232243fe80e98a5e1fa206cc0e90016159425283fd005a32f42b280d9001d038e052805901c6305206ccb7f06b6036401d40e9801a2f1a071c00b0aca12941fe802d197a15941fe8b050016129401685ff001e038c33386690b6a16ec0af84f481c70d6c0cb85ff19ba055411884f500fa2cd206cc65719b9029600580a30c12159402b80590cc2080406c880b0f72038c3fd857314fa03a405287a5123214cc56b40a58f7200ac10081290a3614cc0528749124d04a60d0821a81d3015c3dc880b1806079c48c87a481c71ee410086090cc207ec3f380e30f4a2464393853715ad038e3dc826701c62c140e787cb0ae2247c17d800e81c7146c4818c790d5a131443140d98146159402b80e303f6305c02b85650146038c0fd800b00b217fc144851306e2036402a84dc81b3144c5828267004e00ac00580e9001e03640998129032a199c1a2839905be2b4c26e42898146016428d8c890342146c10dc903160107ee015853f10c22c1417a8c4d1711038e05185650436015c02c85ff10722c14133802700560a2400785130a1e2d740718433173a26342558a0918c9079e41c8b0500b2099c01580570bfe06842cf85130a1e038c2198b9d131a12ac0f381fb18c9167e007828983d61daa10dc289014601642d685650436144c50f80e300762e740f3861a84371594582826704361ab400789e706b619a432b859f0b75086e1a2800f032b06540f5821a8b5b15942d681cf834200ac42481cf02a626322d6c565160a15c400789e70b4f191c46745718342144c02a821e8513028c02c851b051215c4408459f82b600ea2b8c51b0dc2099c26282670a361b84356868d06020b4c1cd44c582b616b45ce8c32851301642ff80a3098a068413389030436079c1ad8288898b1f843f783bf11f90a2601d81cf03ab1eec43c87cc839f1ab40ad88628147015c05180590aca002c0ea87a5180e202c2528755039e07b4144851b098a144a144c8d90d1a15c43e541d58aca075460340a38aca073c02c8289014607b424b88110f4e167c28d85130a1e039421987468b3f00ac46c868d0f9a15c618085710b3d131650f80e50e8d0a2602c85ff0bce169c3ed87e9102204bc1df868d0992133c180805b098a061414482a10f4d073e21a835b0b3a073a40fc02917ed169e2b280590eaa20440f68267106a169c423876b001d169e0f688350a36169a3b5c19518111d1e2ce803a8b4f240c10d857195fa065400741d580160754252c4a70ed5075625281d303aa2ba224bc32b04ce125a252cae70eaa)) (q (ReplayFast.packedGroup 6 0xe4233fc7f30556005c2ff85fd011619fa49dc7f30556005c2ff85fd015a022c16f8019130e19bc09f816309cd1fce056808109b60fec22b81d089cf29842738aab0fc5139e53084e715560f9c3fc89691552254c2cd467f9292268447f441189ce25221c5c4af0cfe132a1a3c19706723002155c097015a0b7c00c82ab0716104401d83ef012a0d1a208c2df00321fca155c0ad05be0064039807d015624ec63082ab08220fbc01d87f384be1fca49dc00d068d0aae63083c9109200b413282aa925321241f0802c9137126c20740ad85be02b423184ef09e2022c494889b05460c0419c894914c22a945a6492984d617fc2d8889b834a13bc05684f1011624ec494889a927702b433749298bfe02f244dc94913ea298233fc9690a3a1fe2155c1dd05560e4201ac039006a097c0ee889b07210e2e16f8019130e104c208815d08a62124066802c868f003c158c197036e076a05ec2df00320a7414f83fb032e02f40ee825f070e02ec04b803b012a003c1f78bea817b0b7c00c80bd056202ea05ec2df053e072c0cb829d066e0cd419183fb117e219400c816302ae0e2c15880bd037227b401d849b068e103c2408928868f0d1c5c1867f0ec924a630d86770ec90176160827900b916f623c84830b79249e2f181a7033e2e0c228802c8ec71d8c33b491d8c5e18c436947878f0e0b243b746e381a205cc17640dd8c760374371491981a20bb248bc21103f124560d282dd05351e262f885f30f11243602d8a9a92070ef441d48e59206239440449038be6280a478c6210fb9226644c88090bda1f7a44cc5e9113116a62ef81a30059117e0d285a91601027e297892d11e6286c47f85950b2e117c08c809f142523b63ed88e98bda2012473c7db0be2203a472c5ef0f2d17862fe85e0888f0b7c4c7425984b229c20a0c1411339110622384410b29231e1178ac6918315c434348b184ca2612450c02d0d3208642ef48998be21f62441c157125121de5bc832b04220bf2436c7d116ce1f4a431ca730c39218649e87508eab1d5417f483f907e1fb242ac7df0c921f72428c0a30efd1f5e3eb87df16761f72423c94f005920fe32487ea90730f5c5d1483590661e0210bc26d041e085c17b425b84b6039a419ca570efd207e08e83789033019c148481584c21fce0dc81dc832b065417e47e18cfe19d411a826c874f1a3461483a68f431df431487788f071a6422c8ba28ed7069c2ef475b95ce2ba414e81a700fa00b2005c5e30016177a3aac78d03f11d4e0a385968e9b1a7c32389928e931ab413186570ced1d1e25c86868e5b09940d185b08e3301a429884ca8da3194436846e38c762b8205ec01901791b662c7805e8a0712c4281405184f20142365c32d15e51176472845c8b571a9c45889a2817b13bc05e44b58b562db200ac2810029057e2d5815e83df00ac0f74051896a0142360c27519e11a5e1698bf48ce30afc360466f859a22fa218c039086119a62698aec8c070eb456545b185be2d522d6c04103c516a64ad83408b3f06945804571897623b229ec19f0bbd141e2ef85dd18da05ae4128ac70c3d04b608a812d02d5021e02a8103010d141622a867e89af00dc5af44ab833e178a239c473089a12b2252c29b030a2132243c17d001d052e3ff814b0ef9118e0d2821e87f70b6463b43e184ca0e421e3cb570c362b1c2f143a9857e1d4a1d3c1c110290d2e13a8bee84cf05842dd4057886a0d2a00bc057002e2012129c42d1229078634289e2809732cc1d340178096005c62040a38c421df200bc00b03c2028c1298057009618041fb8603037e1e9c3bd82c1002e099c1d4888f078d099e13386970fd223842578ba50f7609d43f985d312110f1e3fe87cd0d6a290c34d8ba30f75005e3bd82c10a36152441f85430fd208043fe806711b62afc26789fd139a0f0436586cf002e051c05443a9885a0f1c39643a38f360b043b641e180ae012c301860104a6078462083a30ffa203c1b6809d07c2102c20483a90e5a223a1f0c3a30ffa203c16f836d0032027460a83a9001613543f488ff095e022c27180c307ce04fc4bc43a98a36152441f87e9040215bc4fa88f30b2e03d41d443c78936318a1d3cc110d3d0e8e16f85430d56058c1d385830b0a2fd401d425989de13520f0c04b1882012c12c86b503c21a44129437b8432085c0eb425980ae012c300825906020784051825309f2002c1338ba30d2e1f343d387e918ae1eec15d8275051a01a448f86a3068b224436c425984a61a640f0c0a304a620fc12c833103c10bee3e682bb0f4d07860f088ce84b3012c12c825285eb11f432e41e18c8e1f343d3861b0f7607841818275175d028e12980570096180c05183390d32153441f8289834230c2051c25300ae012c30182890d6a028c348428984a6150c02582891966203c34c832f0d421884660428980ae012c30082530a86002c34c85430682099e251872c84a7015c402804b03f508e6012874d0a79086e0fa818283f72f14407410b8212042c14e41e791b2146c26b41d189de2bda0e7c4af13a506d60f682fc832b08e417c415f84c6195c5b640e7974e0d7c1cb40d993a21a1a02cc009010d012e02b815f009601640da88050aca17fc2f380d901ce234c17740e78aca24dc07382ef0fb61a8c34f88a10f7608b43d3835904ea20343f4864f077e) (ReplayFast.packedGroup 6 0x20a2233c4670fbd264603b8c7c8b5b0d4c4eb457b8afa1b6c541857a8717292c1c542e5853e069c172829c89a701b400085ac867f250419f8941034e0a844a081a709a6178a4c7c56713662aaa29dc5210a7526360158b4a930f14ac3694985848232724bcca0b0f3915e625b8579011e1392461c2dd118525de13b8192903f0d5440f484f85a2213a060c075018125ce29589728cdb056c356866d094e19fa462c0f9118925a634a83fb0222158a32fc6771312197a021c527008525962788ad890cf160458d436386c631fa3d0c96510ce0b243d049658f320b243c046c98d5a21241ca839302c209a40164401877e17b434085d9031e06440c489cd0d921b3c2258445099e100403380128afb15f41aa86a2916b058c35684e68ba70c5454c44ad8ba6276a23bc8f30992210445a40b1895a00dc23b80b081b3062406c848e92c7058c16a839892c317e433a45398a9232da018c4b10a0213fc20480cf00621082032c53900c92576589862f0d9e0aa454186a0928b0d544a2495b8c9a0d4c35049538aea04742cb404380862a5a4a1c2bf0ce20a4c1068830927f0afc2f785d917fe271c1068ac0868b09e4030828e81b31a0434280d881ab026406a8c7c81c313b426c8a1700e901ee4f28344801f01ec00740db81b6003a06ac0d5001d026e070800e80e301c4007407380e6003a02ac055001d00f601e800e8013002404d493d8ee61dd454c878092771e143d789b70f7d208600c882087fb016c54b411f87fa047a494c53d124f01dc14e4925895e2222481c56b169d03ae08889410a9201ec10880ea813f140c04f48f181023212329c02f0062194a463c6471249230e04080c49137043c10c82990685225626a83db1749222e5cf86908493092448189d8910b193410440998132003a081c32f15360bf402a810301d5220e0b186ad073521f62fc894e90f7022c24c48678f2a18a43c8420f8722219c10782f690cf09bc11782f68113043c0448009037921861318bf282831e5c3c28b070f2904362cb81410b2901f603e810c908701f4168829c8fab219c34886930faa044c493407780ee003a41ec08705391876132829a84670e541cd823304dd029e16b8bd480df029c054803f00dd180e33a86770942180c463861c823f2e0408f47f9956e0a3c55f829304f20c4c41843b98d760ee435e47f3907a186a3e1c45709b51ed61b38a908f1b093c2f581c28eb30ca417b475383ea0bf2133c6ad04cd1cee5c38bc28d8f177c2ee81a710f91a5616c899b10920aba226c44d0c3119fe5d38361072d16e62dd85b9095213d233ec20f04dd19062758a1c882313c400c8410876f0edc34a460f89da0a122d8c18900022afc14580fb1355158635d89fd073a1332281c69f045a1a8a273c2df110913862fe881a893b1a442ee84570f8503ae19780eb15dd121e2b589c888cf23c43ec444188821322223c4b70aee10f427183a50841104625485ff0825103613585ff0cf90eb613586ad11290a162a984d8827f13b450b406580ca132a05ec1130bc6115c1d68c810059010e2588a990992083407d84490d9e1b1401286ed0e661d64206804300d60a1405e813f0d0d010e00180431419103625884c908920efc1d98641017a01ac02180410d0e183c28140bd8992112442080bd0d6d102600180410a061bfc1f3c46708410f2601385608297052c3e740538ea2014c430438b8f1a2d6417c43478aa63162157ca2300590aae31a884284cb069c016425f830a0a4a0e9c5230ea5072e4b487f9100614743f7413f825629aa05ec48f04ee19042e48686816b04e42c540ad8d8e1cec25788ff09c61bc400183ec812b256c0164035855602b42778095017a0ce401a8409080a02d4052802c816b0b7c45f8a0900e60d1c00780b506720b7c60c81d307220d94445803a806b02f419c82ab015a13bc04a82df003200d4132825f005a04fc0398347001e0e2c3da81cb05130d94159413f85be22fa01ac0bd0cde0aac2d881a1005a0b7c00c81dd017a0ce40568073016a121c01a8289071502f604a82df055e016c4b0813f08c602b427784f1017a17fc00b8a6107921fbc3fc851d11710f264b489a10b2d0e2e1e4803b07de226a05ec2af00b602f2157c0ad09de13c43f484af1546132a144c1cb05110aae04a82df00fa05744b0428986ca220a056c095088e02b40ab82aa815b0abc00c80ad0512005c1c58265005a126c2128cc508290e2e04a801905be030400b8073015a07742d8817d001e06841f78beb00590a261448095088e04fc00c82df018201cc040805b11860f9c20688650715103616f801904d6127c0ee85b1082605f41f7800e87cf17f42ff838b89ce29841f3838b0fc6138455a42af8512025400c82df0182020402d82af133e11fc23b85fd0bfe104420643e78716165c4b487ee855f006404a844702ae230c2c5428980320b7c04a80c100e602040568347001e111c0ab828907de0aae504803a8513006416f8095018201cc04080ad068e003c19c82ab051200b2155c3c9081a115434c40ad85be01f4055c15d130d025615585ff0bfa0b7c04b80950fe624ec02d807d01560abc33f83e7015a10461d8887b12910f9e24e84a300760d8c49440ad80320b7c05682ab012a1fcc49d807d01560abc2ff85fd011610341f38410855f0ce460c81d3055e))))) (q (q (q (ReplayFast.packedGroup 6 0x262063c5fb11a102fe0408b3703422f0204cc339185d015e1e584d4809f2b8c128404585b6220a00ac02d170e224a005c4eb15b1000600581bf002a1c9c000400b8616002c34682810db2269402f80bf018d0056185800b0d1a011413a82e3037e000429a80f3134e14ac17486c105820aec3e381730ede1f143e484ed0132047c665400186161a342258045041609d436286ef0df20002005c057061609d4346800b002a14d407980bf05d21e4c1a7826b0c061ff200ac30b0d1a112c022820b04ea1b1437c801500be06fc37780018d0e0d6c027800102e60b9c176835901a1013e022820b06161a3422586d70e2e1b4c38386c50df209d40c9862903c6013c068802f0242081200ac04506161a34225820b0d9e002c02b82750b1e1ab40b180bf0dde1a1c3c984e7069e0bac454817309fa2734518400b86161a342258057008a05ec13a801506b6002c0e484c10e4e1bbc61b8686839305ec40087f706161a342258045041609d43f68a3109da03cc36081730132202408fc72b0391026610586290ba2078c3438717097612e4361400b82f600541ad830b0d1a112c022820b04ea25d436986cf0e0e002c0c488c080171fdc0c2800b1011015e022817b061609d402b877f002a1a341ad82c111ae25bc1ff820b08961b14369811f1461015e04c805f037e015c1ad830b0d121a340e584c100be06fc2258045041609d43ba87f1058225bc1ff86c50da6047e08f86f90e0e18a41d440578132017c185868d008a061427c801700ae17342f283b10522081c42d801d1369081e02f81bf06161a342258045041609d43f28773040e25d416083ff123a1b1438386f90753064c4b886e280af13e418580990d1a011462e860900ae300c2eb8207052314bc4528776840f0c2c3b982c107fe047a02bc4c101320c2c346851b18ba015c304805f002e13e4135844b008a082c0c2827505a607640db803d023e1ddc3bc89750312174436987470d7d047e185868d08960114105817b04ea0b044b786c50dae28c456b86f90e2e06240f1897101a1026614882070b1e0c2c34680bf0132031e4d380c681331ab415a80990f25031e13a804506161a3422586ef0d0e082c2c7828d09860d6c51840bf808a082c185868d089605ec13a83a9017e0afc454828d134e2b5c06384c3023d0a462c7804502f60c2c13a868d0896082c14883a9017e0afc4d38a0115ad0a46148835b002e1dd21adc04504160c2c346844b097a261a148c04504160c2c346844b04ea0b0446b896f146212f43694207840e163c22d804502f60c2c346844b0416005c1ad84c105221dd44d9852b15ae1b4c0c784bc85230114105830b0d1a112c13a82c112de0a44518435b808a082c185868d08961a2413a893d0582235c4b787e30523270c51d420789421ab4022818506161a3428d89890cea09a432a848318ba099c10385e5005a0f5c4c5420789421ab44c485e504d20f6c5c382670059047e27e8a30813309ac1b1839902b60eb401d801d1029011613a830b052224d40bd868d089603f426985cd008a02643628ad70df21bb416086870c220b9c176812100821c5406840c784ea1a1c05f861105d5026613a830b0d1a292404c88190a5e1304318820109a61c2449a8689057e237c3c985fb018e1ddc3be893d0ede0d6c3a4811f0075031e1a782e30a2a22d462b409984ea0c2c148820705da01040638a4902420d3c31884d30d1a03f4384805b126a1a2415f88df05821e4c03686e70de6034427c885901321dcc3e288b50395180e3568962813317ec17185df0bba06641e98c7d026202643bb877d0ede2e743568602808b09d418582910d1a03f449a84c3008a24641038a4905da048427e80d10dee1bac4d84919808a130c07e844b0d8a1bb44d844d384ea0c2c148868d01fa24d426984c3008a24644d8c2c100d92466185868d089609d437386ed0de61b141038a4905da0d6427e80d089a70c2c49a82c104ea3174304830b0522134c4024715953201b2269c30b0d1a03f422582750c7e123c36286d70df21bb438b84d303c6149c48c4709901e05ee4db86610c6618ec18586230d1a05ec00a870901e61b044de8173151e1c52384c63306161a34225863b0c4609d436286d70dde1be438487170d0e064c4de804f02e632e248cc72706161a3413a84c300c21a1c0688121136105ee185868d089618ec3118275126a0a4416080fd0d8a1b5c37c86ed0e2e134c26180610d0e26c41ab835902f624624d8c2eb115226c40bd49b786161984346844b0c76188c13a8a990a561b1436b86d30dda1c5c00a84bd126a0a4416084d2897b0c2c346852b089609d425e89b6840b081417549bd861609d417486c1044a08124dbc6ef0d0d26ce185868d0a562474225830b04ea26cc25e86869367172431889b2936b17ec13582d303bd26ce4e28611136512f627e84bd02e61b024d9c0c905d91bbe1058bcd0ddd26c601780d091831bbc460472b80b60a440c2800a8ddf174437746ab8d5621c21f6c3c50e560fb24d5c3cb1656136a2b4c1a506022c02073c0e70075122e24585690b29232e19f8b3084f7171413d40bd8d2612742f18691017a17f446549a3801a10da4cfc4a307ae10524cbc4d909aa01fc3ae42e581020b924cac15b0cfd10de30d861f08fa10da414c2f706d22ea2047c08f011a) (q (ReplayFast.packedGroup 6 0x1cb212dc02b04b5115628787f4888714443fa441d8a321fd21fdc02d00ee31ac1fd81aa87bf2ca428186da808f12dc0238500823f13740e883de8193047c30d404d809a107420c80c8886f05fc48b4431890611e42db44158e9a2d3a202c7fd13ea1fa20a1c14306aa0de2200c61f0c3611f441443c98576281a1e0c9c70c862a540a4875706aa0d4c5138032877313741ed874e876f1af43a243818576236429a85330c62293c35e8b2906a60e021bac61b124618644df8bec83170aec53386bb0c5a2afc532818a855f0d0442182ae84070d4456d83750dea1af41018a38876b0b441a088430c390ece1a8859313910a4636988310dd60a421c8c69905ee07b44a0438584f21afa1c0c56d06f90dfe2ba86530d3d0df6368869e8627140c0f3424f86460a8414e82d9035500fe01f86ba80430aec010831313c601a4149868504ee09e426684cb077e0ecc07c86b706fa1c0c1278192863f18dc1df84010992112c11c42f583da1562175c3d70bfa1772172c18d00d2175c3fc42dd8c5a18ac36742d795ce0f6c2f1829909b90b0e27682d105c907262258a3080af015c26f40c784d6031a08fc61903e607b40e4803b084e10c408f42bf8c7220ea15cc63d0d7907760438bd282e703e4518415790e6137a06ec16309da05cc4248c0481831ba436d80dc80fb13bc03e81d0815713bc05580c102ae077215bc0fb063d0a46266818d00d509664448b151075091e16f8071017509163f788d90f8908fe2b289a1172609620f8c61f0c36135c23e823e83cf254c4e088b283b7254c14841b189b2135403f83db1141060649685950d1a28f42228b9482ef0f6c46541718dea0102086c1810f0d03d65ce867514b2101401684270909028616489e080c7058c168832306ba0e54356820e802f06fc5cb844b00c61984402818f056e146c00b881101421fa41a280f50ffa1a9c34d83010ec207c207ac18f0a6224fc263894281431a6418087610526176402d88ea802f112c15b818f062a18fc145876105261a1413b82790bb203f441883b90da61fa437586bf00da0ed41ce87db002e1ff415c82c309c6091c51a4063900a203c05081bf056e063c22186370f1a018c31980f480c70db403140f594da2042050c80f100a06fc269863301422042031c17700c50286127818f056e06fc28d836d0cca112c31b878d13f623d4031cb03052605c407a81b30e1a1b4a02ec0330e39005e2758017100a063c1fb84c1058218fc31e81e700c6017435e80250d9e04ac385871b0e6617641e180050442294200bc28107b20afc40880a1021a206c00b85fd0bf20f24407862303b62032086c3d90bba0afc4088a85014215442aa8b8709d6027414085f9101e00043dd8623101a07b44d5843681430b5c15f881107ee0b044ba881b0bce005c2fe85f90fea1e4c40784b70ace148429d8ab51556165c08684ff011a02840d88244857f206c1ec83f7002e17f43fa87930bc6061415f851b0aa61ff402e84b7131e159c55a8671048a13fa15fc5f90bfa0a0415f82d78c821ff215fc58f14ee302c3dd4297859a129c25083630d910a3e327880c84ff1ea4033877c822304442df40c382b2025c06140cf8aee222411a85010dea033a064c0c904fd05b631f86ce8083010407880ce821304240b640b1876e114c058409b81360be2129c3c10a4a23f211ac57d0a06209a10dc1b7043506f609585d8835b0f0c2ec417d82fa06f20ccc6390d79059e36d863b0d9d054e3da803a8207066419c86991282040c10880988207066419c86991282157435588d3180a040c337861b0c3e135c23e81670076054c11a82970721040e469861b0c3e2d5c17a40eb86721aac43888d3112e302c4a081ed12fe040c1c080eb117d066635587fd11a606641948897035a146c40787f511f61f6a0d6c8d30d56302c0ccc8d3101e1aac12987f50fb606b415f8198835b1aac43888d3051e094c3fa87db0f7629dc00e8601035a1a6415fc51b11f61ff2129c5490d3221c4347885d11a6094a0d6c33b07120e140d6428f91a6203c04e86ab06da1ff43ed8c15120e229c07c8a150d3e193408e8a12833321c4469828f0d32181c19e837f070a21741ed85e302d606640e6842b09ba01d42c682b2815701fc055428f8d56177c2ee83db07a6217429c84370d3208444a04215857e0852055c2df015501f600c82dd00fa230a10ac18f051d079e18a82930ec2016c2ec83b103cd076e2f182eb0351030600c82d7018200ec0dc81db005a0f5420a845509a9077604b88208183006416b849b005a11d41e581db036e04c406041db83b608540ee449b87aa126c20a4515986612842538995007513f6325882689cf1b6c155413b82762daa1b5c4d706d511c636b8470879300ac1e4421f832e087a066c2dd0199137e00784d889a7203c2f5879284cb0994618437b836e0dea261c4ef09bd12f601c82d306c622b2235cae703290ba610c819b05a20ba21ffc6310c5e1b3a1d4c19f08d50d6e57b86e501021f0c5c8430b88561862176cba707250bae0bf884b13450ba6039829c85cf08bc33e42918a0624b450c4251845e0e42103c16312c9081625489608397069447841c983ea07b404d80d7085600b20d7cb6f0c3105ee29b81ae82e7154442b412184d60b7c5a9411f81b600b2079c4ed178201fc39d40d1834a) (ReplayFast.packedGroup 6 0x292c2a9838f0a2504fe2a984eb09aa0f545d2410583c6154c08284ed027e183c0d884d500ea01fc2ed8bad0e7608c40c14105870616cc0f183f50aa60e0c22e804706961a6417785650a26041401682130b4e186a1facbe70707078c2a9838309da22521c1c1e30aa6011c1fa83470d320cc45d1833307b61cec2cb84dc83c70e0c2768553008e183c26a807f14e6078c09a842f0d320d0c109870883c7154c1c184ed09aa29cc30781e3068e265c2d5434799662b3a0f1c553070613b426a83470dee159434c8ba3079e078c5a743e98c8e2b3a1c1c38307d210fc2d9cc57155910fe2a980470c5e16bc1a182130d221c2426e8bd7087d16be087810509ba29cc28b4431826a11542d184d88707011c1f485530706292c3da859709aa29cc2d78b7d007610c430c45af806e318a2cbc88b0aa616cc2d785a30b2d0e0e02383e907ea154c34c833309ba1d745398933070621ec63e438394e60e0a2cbc69906662e8c52584d10b1a1ed43c184270076156e1b4813c87eb154c1fa869887d3011c2ad83e90b2d156e388842f0aa6011c34885a30ab61402388c0470aa61a641fa83e98e2215dc567849912d612dc28189eb10aa11bc1f4848f011e2142388c7a915721eaa384ca730c3d1bde53a845483c710b40f185ab926601d22cbc55309aa0a14525814a8ab7115452586f68a03144c0a58bd687eb154c5d1834b07e910fe525851282cb0d443db404782ca011c1978cda8873322c177433f8ab6013438484d882cb16ac19f816488330d443df433f808e0cbc62b4165808e2ab409b83410ab60cbc216813502c9013602684d882cb156c0f18bb2808f1a6402385250a3612dc2bb8acf118e13fa0a5c517087e144a08cc4b7155a15dc39240ef85de0594556404d826a10e426a4047909e1a642a9833f12820804292851b05021ff440285670b2e12dc555814b02322dc402384ff0a02106402680ef0d8a09ec56e470d8f6e27fc48f470b939227a434f442f885e1f3c55c87d0885f15dc55689c919822ae43df405d885e0172261c08109851c2621681348e0f10b428b43b9867e1d3c1dc8699005200ac14c889e8e070b143c789ad0f09130e1ea84c28d5710a4007444f824e2c621a5c1e31496145c289844f17ad078e26c84dd0b46113c22a40f18d56234c3ff8cb31242149434c8c0b01e20c0442e87bd100e0f6c1a540f18ffe204c37786350c6e1a6460583010f7a24d444382750df6291c0c489c30e2203c40f146fb84ea0a3418482ab12e21ba444386da87831f743e787ff0d6a19841e0425f84be178a377c86b0a4a1bbc37d885d0d461a842b28455085a32ca37dc86b0c5d1bde53984dc8ddf14945a246e7889e223a371c43308a91b46006803915ea07e2361c91b100504460168673053a13d4088439b89a6104c4248269098a0e6a0ecc1d703b217fc00e46c1963e003a151c16b026a0a8a35fc42d0c3d1a6e33f89930a7d19fe21a86188a6310b463143e38fe607b4655882b0a160f8a190c5310a5a0c822c2c52d0b0901c60b1861d105601c419283e080e3058c209867d085a2e9c038802c8cfb209401d851108a918762198cab0c3913f632684fc8ca7194c30c46698c322ddc329c42d0059190e5ef88bb0bad1906194862f8a4a1a62038c0df0ea6045403884350a2d18762098573886601762878454809f15d42b9869d0cca0824571805d009d18462b5852103b5180e21684548beb0cf442345f181be145a248c4910ade17c424986fb114e285447f811908ca221450945eb896e2b3c281886715ca11bc42945e18a4a302a139c4c70c81090e160877a83770f5c25184590852151c17f80e50a7e00ec2f081bb04e6090a2f2c51b1482137a130c5fb04c219da2ebc53f0a2515ee168875a8903140c2bd441389a6138c01643ab882612041d545d1803a22c4016447d8d5a128423e8267125d031e35680c68477098c11d867a8b7f128428785ba8b6f137c45145b18bf61ab4135815b11a219fa2d4c5650a25165643e876b1771091e1e6884702ba091a2c9c5fb117509062fd865f0cee090411d82f68b0f1a4434985191745161622484ce8abf14cc2af45838a7e145a0bbc177076915b62b58180891b137424684d88abf1464016455d85fa065421b45558d52153e34986910a32217209ac455026a145a21cc43f08722fa4289454d89de224a2a5c7550b12144a2a4c7890f2e17dc3ef45478bba178c2fe873e8127024c01d43a385020b041d180010f011516257856f11e62224433850313aa209a12bc4df0d2109360f9882884930934124404f809e095a2a1c2770b61027e2b7809e895b1a0c256420f86ba083a064c993019113e627c855e8a8313e42c345178a2e1fd2289c5130fe914fe65387f48a772d843fa442f885e1fd229cc5470fe914d62a587f48a67153c3fa450b8a161fd2286c50d0fe9037e06f87f481cb03943fa45258a921fd2214c4290fe914662a687f48a2316143fa450f8b061fd2271c5450fe9137e2a187f489a715043fa44c78a7e1fd2219c4330fe9109621287f4886b10d43fa442d885a1fd2124c5f5049100c62938030816319a4058420f85aa083a204c52708110e9e34483a686d709041b5401589d6005224dc5fb0b510ee619f83b8814317dc050435b85b60d6a23cc02b10ed0abe16882ae85630b3c15844758bfa))) (q (q (ReplayFast.packedGroup 6 0x256c36d86df055606341dd85cf0d0e053c3d340ff81fe04f6407813d02322014326864b0f4e0bec25789450db60b94155413d814e01a207fcacf0b6d01a60348cb3027a1f340a280ff100d05166598145123e1ef20a2ccb30c4204f63e8891f0f7d03fe665871e80d304f434480470b1e004c5fd82fb17fa07f41fb81450292201c4f586270c4a1a94492895b1076209c36d80ff13c601a43828743052609dc24a87710325052625786370c6a0b94492895b128a20ea0a2c4af10262024316862b091e11dc17286cf047204fe2bb8480827b0d1c2db40a7865e228c17a8400807f1a1c099884c8027004c3e64021895e299c47f89f304f600fa009c02100260d4405387bb06a60d441aa807f159e01fc30486470c9613f44c98b770e26156434c8ba308760c2c01e84468253037c01641278a2200ea009c021008e004c35086470c36186463685e3042215640bf86a30aca2ab433f86530a76144a009c0130d41046602387e8802720140538899008e1fa44a2864d0c961b7c3668119058a0b1c00987db077e21ba08cc6db021328cc1554105834a181a053c0a708321efc010891f0c8e041416282c705761e5c3bf87ab055e2ab42168618820b008405387bf0832224448f86a30c122ab42c084df11aa088c51740a7808e0084084835506a604140538acf00fd029e1a7897f0ab21fb432389930232277c34c88a30c320c045d187ab18da097c4c0898d084e178c03381cd0076029c3bf41198fbe1824404815511a904260108aad00fd041616282c705761e5c3bf87ab065e0abc2ab869880ff187426f80b90cfa10b45d14021804201fc66081368173137c34c407f804201fc3e68b5b0e3d01fe3e88419026d00860238021068e137c3d387cd0fd2203c34c8ba30876203450a87db11f21c7c0938104804300842db804700be228c2ac85e5034e2432010c58f008e1a2403f8bfb05f60424010805f096202e434185c104a615dc49287cf046a0f244f186bc81731a1c23388f7050e27ca010cbfb05f602e42e087cf0fba204c3f58021063d04265fd87cb100e1f6440487e70c4a2514492810592b60084313883a817307f42338bfd11ee0efc1058cad095e112c172823880ff011c451855909be017c2f2805b03de0d3c556405f8fd62ae43f6404d96ee250409f40478f9a01fc09e81190172011c082804d00be121c3dd405f85f604a43db830300be17ec4d7828a8173011c082807f0a4a04244e487ba80ff013408c8923028a04f402382fb009a052403f856711161f6c5948acf017212dc2378a670a062e8c34786df07b6053c309407f8ace20343ed8b29159e193c28f807f14ce140c41d86df04020c444a0869917460f6c5f7814f84ee0e120a4c1050ff9051609e804d008e0bec292813f8d320c045d183db09ba016c12f413d808e1e9a08cc105009a1ad422e888b02320d44377870c82331edc3de87bf0c922484292869081c7074c15540938312176203fc1490a4622e2026c047020a01fc02683f70232038c5568acf012608b409e87af04ea0d6455a84b708de1a1c36f8739141d04f6116869d13922ad425b846f010a17aa08cc07f0a4a041402382ef0213159453781451916144c1a8814e81731a8c1a7839080ff01fc082804d07ee2ab456787fd05c608b434e84b712d6113c44486df0e722b94042c003074a10f203fc105009a01fc48880b90a4a011c3178ba306660f542a684dd149602142a540b98a4a222c35a8699030a2e8a05bc53f0b121d5203fc525008e1a641988ba307aa08fa026c04d00fe0414077409382ca1f22026c04d0a4a01fc09f8105008e1a4434c83010b5e0d0c49c821304321c2426e84d500b613dc05b80b90c36199c0ef8a7716ca1e6c17d8292809b01fc292804d09ba29cc1c78454809b011c08282fb0a4a013426882ef0a4a29bc64582750c2501fe03f852512820cc428d811880ff04fc082804700fe1a645d18333030a15040c28aad159e0d3c32389930616042426c84dd09ee29cc229886303e60bcc1f88c7d090a024a084c99300ea13dc0848a4b1656163426a813d14e6114c43181f307e232a20c2c42d0a2e060e34d80e5173901fe023810500fe2b3c556869d0306136426e84f70762027434c8301100a24dc3d3828f0fb6078c47485d9050e26ea0c1c04700fe2ab4567869d00b6060c04e869906020a3c0f1418380b6041402382fb00fe2ab41a78acf0d3a08b4323813f0d220b8c34484f7149613541d882f905fe0c045d1833308760f3c22980850eaa00f411786790bce201449b87a7051e17640c883c1051a182c342843c80ff041409f807f0d322e8c0c184dd076229cc0a5875d08a6115417882f301ca14fc2c48c9b031630240c288ed1849062e10b86050cf1060e08286990602011c02d8183013a062c539814b08aa03942b285890076116c0f1c2fb0a061e9c146868504f2219c0f1418b85f61ff460a88050f9a1a7c281828f128a1f6c3d3882717de203413c818a83c71bc4272418389ee292c0a584d480ff037c0a584dd09aa01fc27b413f820a1ad409f81830a4a25042178693042606c656786470c35060e0828b44827f041435a888a81c715dc0714105915e041409f855309d613541e58285036201fc03a801503c61a640f5889b03e2060a0f1c1050aa613ac09f842f009906c62d98285008e) (ReplayFast.packedGroup 6 0x27fc567404d8006004c02983b901421cfc02686bf0a4a223a026c00300a60ee4050873f0c36191c490804c8143004c2f183d90205013600183b900a6012402387a314162b3c3db86470099023e02983b90f56101c05e804d0c8e248202cc5f50d31014e00984e10205008600986e708a9000e4078003008e028460780038006014c010880480a7004c04c866f0672011c421884f0d32014c30680590336187c228867280b3183403981ab0056187c27c843480a7004c19c8699013219bc15781970a3201cc1f4830a8043004c00182cd013219bc02380ad004203c4609834f01c6023c0438053165e01641598533001204e428940538c1a014c0f882b2811f004c19c862e804302b41718013000619bc02d82cd0672029407886e912e2221c36f88270e72038c0658087011e15943f484af0042286c266839d15c9032e00983390206064436040ad8026000c04c80ad0c1a1eec05cc01306ba1d62056c0130132065c3dd801306ba03ac0a140a18326201a001c003196623bc001804704b9000e050801301e2000c05c809d06da1ba44b888870fd215bc24880ac8007028407880a3013a004c44380b90dd225c408183f709de000c292833f111d000e2b58aab0bd6000c37840b981e21eec051c01306da0b8c07f89210ad6193432586a31166049455540a1808e004c1b680b901461fec3bc87a50fce019c48d80ef0f7203fc4f5880711f21c7c443857511662b8c11480df11ca1e442c286650c4e19c405085911082236c06584b3000d03be033827511ae0c1c2a240a3808e02e4077825d014629dc5628b730092004c1b686890c4209fc3ca8215120205c449840a381de04240518b728213011c05c80ef04ba240c06f87bb02122dca06fc01305a60ca41ae872912ae037c1f081650059028e16080a2821317a44b888870dd225544f281bb02121df20b8c637064103be02380b90ffa05c407741bb84ea279403388d7060e27da077c7fd01de1e9c3f487bb0ef6019c37d417180260ca407f81710fd1064e60388f88173201405c80ef84861e9a05cc0f101721eec3bd86e9110e25c436d80ef0f4d064629283cb086a063609a84dc81c71ba444389710db615ac071877a831715d445940f1808e1ff205cc04700261ca44ab80f101720122078c18b002618840788b748173004c1ae832905a60f8405c418b80260d74194839082ff124c02741718962147452a4143802620b44bf8087049d04ce371851301ca00ea07fc0ff002614cc28c802d023307b41f140ff965a004a077c8e3055502f6320801281732504605404984e21e4a023c7310025010628e848b0992159c55a88fb14b601241f640138082011c00980b9017a1ff433086090fd214742b584b112a611a205ec7cd0172010405e8b5b111a04ca05ec183017a14640c240bd8f6a2e8c17c82fd06d207b401d802d086614cc2f8408f817a144c299802c809314b4220404180260104077804880830b8c02481190266203428e856b0d3e140c3e6864f0afa209c48d86f50081012640681430092004c3fe87cd0b8e17243418119182a03fc17d87a711fe2b5449289450a06023c4f786f106222c920b2c5190d3105562af869880930464009804702aa1f3460a87fd0a061a7c59484050f4e193c5538a1b00921bc4413827700ce15820aac0ff0287004c66d40ff823203fc451851b0a66146401681a7120a2a6a089c90900ce1752084c2dd0c5a170406c89cd0d0e09e441884cd050e2ffa020c0410dfd03fe3e68805002603fc02387e90ffa203456a869f16522a0c16e40ff8ade04ca05ec5190c0502e607f80130d6a011c05c87d50d261a4408981550c8e04243e4879d1242161c3d783430db2086405e410980261ad407f80b902aa191c24e85e7008e1f5417d86910a361a4c08983010ffa050c490891f0b0e0f943df879b06860424100821304321fcc05e865d127608744ce8a2c82ab1a4434981130c361864109873d005902e605c87cc8213078438c40b9808e004c08482fb0ffa1fa43d3880f01722012084c0130d6a011c09987e90d22146c4e081088293186c30c873f18da178a0a0c51d120d042634881090a362ca4243856b12361bfc0b8823481ff004c05980130d6a04cc481858701fd04ce00987fc82131a4c3488519068103fe386887f1676304438587be817317a431b895b1652221c06c882713de27f438c40b393d233ca053c279106204cc2ec401380261a9c12b8adf0b6501fe214845880f70394288851280d31eec50587a68027004c034807f00f602cc17d82b5014e04341da855709460f5c2558459129610ac09882b306d60f1a059c2fb014e1f341628140814f17f422f407b80fe16cc03f80690292004c26f80b902120c041a0811905de01ec0598cf50f5e25e449a85fd135d01ee34e87a700f61eea03fc0690292004c03f80a707d203fa0a4cbe7068e01a400984df0cb204dc1a788a301720cc45d184a307ae06ec21284588213128c1eb814881ff2ddc30d85590a8e20e434c406981fe233c40287cd01fe01a400980470fd212bc4a282ef0aee15fc26f880f0c9a042417d82c5058e139c3c9877b031a0abc1d88154821315fc32686db0d3a042207fc0ff0f99051643388b281ff03fc402413d889208aa07fc0ff023204f40a2880e82ab128c0a4c42d08b1051635284af124a)) (q (ReplayFast.packedGroup 6 0x1b4c38d86eb029e264c33f8255042a00f44cc806c80171ab4263807b0912002c287815f0075024e62e8052811f15dc4b9863b142a066411a406980061d92033c61b0ec619dc117826c80cb12dc2bb8acf1112219c28188d480c3026c01d405f896e15dc57d846880b312dc02c844f1559001631f89730c7a1b5c38e86d30e5e1c3c0c7822104aa070c0d980050a8617144cc81ac80130584004405980322a0c567404f8d5a0b540b184ed10c216fc061803a803312dc5568acf10ce0fac11688d4802720140098b5100a5004e3f4801300b2013c00c87a6809f1fa4009804f00b31e9400187fb171a202a027c053009e004c02c87fd00be14bc0e7405f8a5e0a0c498405985f60db402c87a2809f1fa400180130cc2017c030880b18061fec4f887b911b21c9c3e5868d18ba0c0418d860915ae111459f804e80c3004c030805f00a61ff454987cc80c3004c02f83f70cc2000c1b680530c7e1c9c03087fd025e18f44a989c1119a0edc03384650b35018600187270c7e1a1413b8279106204bc264405f80061eb43d1890f00b3000c04f87ac8027004c3f4404f83062f4a01fc4b9097600fa023c31d12da1a3201fc0250d9e1ccc35b83c30125004e40287a70026006647680530fb612bc1df8727108a27cc29b8061007e04ac0b640138f4e004c023801900a5011e17d89f9069a1044090813b1169006631f804f09e212a43c985ff00322c5449283ab05c210343e640138f4e014c023877b058212bc08988e10c7e004a023c2430c7e1c9c06c80590d021a0c0bd89d3008e1dea02cc63f0e4e18f436789cd014e1a1a029c0031021013e2f7818f01b218fc393863d068a1b3c41881bc809b219c12c404988aa10d42eb4047808e1b3a004c3270011011e0338abf139a133425686870027019413b82791061000e00987310005008626283968007000c0108ac300250086009800311a6008443a8047071a011c009836d14ee01343d940218042000a023c0130006011c2fd8048809b15dc28e804b86262ab2023c01300060b4c026804f008e24dc02983ad11da00843f488050f761f6c025801306721292025c7e90f4e09d402540538006011c026801304d61aa401084b7100a1ff43f4851d108a1f6c20285ff0116282432f404984d6004c354804910ba1414348404994be004a023c00300261aa402386470092153a023c047002609ac354867b12ce26fc30c404f80260b4c194835d117901260238048809b004c4698002809712c449b86868083056c1b2839880431554009400990560e5a003c3d30a75000e02380130006001c004833902ee19bc04c83b500b6067c0d380730042059402f8acf123627fa010c69906160fa42af4009901e002400180470042037c03480470006002401080f1000e004c23a855f009a32cc477402181e200840048003008e004c1b6804f14ee01042a487b10f0a124c4dc804b0f7a23e438f88870315013e010804701e20024001801306da06fc0298cb30d3e1a84473804e80a703fc05e804d80261a6442e833b067a10b43298c6309ae326c371404b81fe181c2834021901e000c0048047009617840108a77061a100a010c0030012012c023801306da06fc270802119661ff4377869f02fe1f5a025c5250026014c34c885d07b610b43224009901e012c003809d0006011c009836d009a29dc02c80a50012032c0098329041e02e40ae873f1816178c1eb84f880b3013407880a300d10136025800700060134078856b0fd205043ed404d802611d42fe80191176177412383cd0261012e1a380030096028439f81b0801315ac00489208097000c02983468043138447340098c9a192c42a88a7120e1a8c08d80f91425001e001801300120ce404c81a702aa001c0018013001219bc02d80471002246c1dc87ec8013001c001804700120084203804181be035a010c00700420024023800300b2012a004c047000e20043bf87ab0582000c4e787ed011e240a003c003008e004c026800701a219bc04c82cd010e067c0d380410abe145c289847b016a16241b18100800f011c001800914ee02b400387bb01bf004c39480b901ca302c2af850b03ca07a401d853f07de260a003c047009a002453b80070006152406b84030f3e1e6c3db876d0f0a1ec432488f9110e1d2c2498575028e092433240d781721cfc2e540cb880626a43db4009800e011c0268003019600243fe87a70f7609d43f4877b0582235c09b830706120d641ab8909110e27bc0ba8aa68197001c0df804700260db447387fd026e05e4027c04f09261f6a056c007008e02b2004c5fd00260b4c194835d0e5202e44ab84bd07c207e442381b701ae002455e40ad9966012649087fc800f011c02680030b9a010407f8059009229dc3cf879b0f6e1db43c280670ce202b41fb858501961a6428d84cf1082236c1d080068197004c180885d07ae097a056c7850be61e6c03386090b9a1a240a487b10c8e1d2c2498585028e0824238405981fe004c16980ad0bfa177c0d1855f00b102b6009854f003a02b434c80bd8abe14cc28c850918da0f7430c8c6309ae120c59c841c815b004c42e833b07121afc21689ed02d6075a020c003008e01342e684b70ffa01043f4404d80060ee4010c04d015a32cc59085250a26292c01084dc815b02b42b5804d169d02b60268047014b) (ReplayFast.packedGroup 6 0x241b680010026001460a87bb11de027c5a7864700161fa2025c7a70ffa014c0a282e30096002404e836d0c2200643238cb31826002c11687e90a5e079a025c009013a0db407b80530002012c07f8c130ade23bc5a784150a06076c32380990a36039429f843510460ebc22a847f0b15006660a869e8027012c3fe400b8c3607b4005853907b610b42268458801704a40ff40098f4e006400489f905f6004c356826b056a002c063813906ba0bb2005c009058227e417d80130ef20b0406882b50d5a27e41358041027218a41ae877d173a002a009c6ad04d622d40b18363131212842fd801309da16f461940198f4e0024160877b003200244fc80590fd21ff45c6805280db02b43db405980ea049200cc00913f20b0417d8013003201643bd401980a63174304866100021eec3ed801900d901662ff80aa804314843f240098012008404480530f4e19843e687db11b214ac02c80648113008400480050f4e014c4918661011203543e240898ba61fa203cc449062e2b5a010c7a701ae002403c866101a6014c070808900a600144b9866101e60d842d8815b0d5a024401080c911b9038600480530cc2022400480d300a6035c03c8005028e0014330897301c203ce3ed880d00b301641ff40e1973a02440708b770c3215945c3842708f90326253866d019207fa070cb9d007620ac131800a81a7002403c80050d5a15dc4858204811303543f44051924a0b82004c7a7001201440448053101a1f343f48b150c6224941548c3a8113014406b80790c3a167401d80530f9a236428d807a80c31ed401d851102b2025c2ad405181ae0b8c00480790b1e00142e6836d00c204bc029880d0f261fa42578b15124a1c9c31888670d7a1b3c01282590dfa1bcc541873302a2034c350822501c2007c3ed85f70e9608843bd81870112022c20d80510d6d03861fb80e10ef6238420f83c50b8e1852044c35d0d5a058c16a811710c202ec044839481c31ab41a68163040e143c288841304b600ea030c61d105601845ce807b09a6046420940d7809e014a004c00900f2001406b80530f4e050c4918149098e01ec260858f01c21f6c406877b0f261f3431888d9089628c407e88c481c3248c04e84ed01c213640b7805b01e606746398b9908b60ab44af8301051a1a1413c88670fb620343e685ad104e1bc420d86ba8293050c2fd84c700f6190c2c98bdf0aca143c29f869f00761404323826081af002409280d70f3a1e6c0b486e1128a0d441bc844b0ed204ce1018376824b0514029400980a601e400281250012013e0a287a68013248c00f86ad0266131c03d803b04c60024027835d0d5a052425383db04760af426e4149974e00b40f288288267131c2878455084a11f2092c079024a0012097c26b018e1ab45d38240824b09ac2fd80c7098e248c169812502c605842e841258d5a16fc1b18398823b236404f812e80f31ff403c87e91836014a06ac5270d72010a05bc09f00a501860c181f70c361864334867f03e610cc1938060815b1ecc04f80ac81231a7c05b86a280f3024403c8a77000a10e43fe80d50f9a014c3d383811019035606f83750c8e195c34f86a10aca15ac1a78133007a060c25f409180a601e453b814f0ffa00141b687bb0cc2035460987a712ea30543ed880d0f26140c048863106fa17dc36786bd0136047409285710e361664274818707f2071206ac0d500d9012e2b58521009503562b5886b0d3e02de3a6834f0c8e2ddc06481a9113e0c9c17c40798f4e014c0a78149000a000421c80df0bf601e460987cd0ffa0d3c46c851b0a42190c45d8bdf016d01e62fd85dd0bbe06bc45d8bdf07b6068c5ce802d00f203520a7c923000905263d38053000a051c0a240758bf622ec5ef813100ea31f42ee80db07b6126a0a3c5fb0bba22ec5ef83db0936036c0ff414580021eea0a1c4c7028301ec0c1857302a504ee1ae82f680431ab45c38269064a0082001c0030d8504e600183a2825f000c122412b80060e2a090c00306b5046e00189688227000c3d0410980062e3a081c00310690406001886c81ff000c64140f98006252207bc00314c103c6001829481df000c2d040ed8006330a075c0030479039e00186b081c7000c35740df80061aca06cc0030fa5035e00187ac81a3000c3c040cb80061fba061c003100502f600185628173000c1a440b580061e62056c0030f81029e31f82b8800b001440240a5898e115201fcaad06da0512005c6ad0015001600181fb0006001400984c10cc2204401f87a68147159420e40a18866107201fc7fd182a24b431e863f0a061b3c04d86850ae206242a1828b007e17b40e3868b138100fe342892d0c7e18f4367857103120a2c34086d70ebe140c01f862906fe1a2c07b409b90ce232204cc36d03ce146c38381fe80db060c0ff803d8a720612002c05316a2001402987a70f9a163c00984c1000218a431f88d90f76203431e851b007a28c403d80ed173a19a201ec661002f18a4032400b986614542538736800b024c002826b0d5a014c00987a70002002c3dd84c700f6060c5ce85130a2e12d4287842d01cd002e04980050c1219841d680190fb5001602980930f4e2d4400980050f9a1e4c00b88d8800b2e5c1b686610c7e000426087930f76063c31e8221000a131c03d800b173a1f6c2e1897d0d7a)))) (q (q (ReplayFast.packedGroup 6 0x134c3238b21102d011600380f3056a0114038811280af001c15a8097022a015c070804081d31e44164877881c3000402280d70d5a098c13480bd082600b42dc812f070e00ec212883d0885015e00084c709d6015c26a84d907aa30fa022c001052e1ab40b18861017a16ec2698413109209a402240bd8a1e049a053c00110be09ac020809781c202f41b68007012e029c0838147014603a2083c097014e0db404e87fd01d315bc07481da812f02f400380970ef6028e1648792812f1ff405e8093000e0ad462e80a3005610b430c86bf173a27b404b82888147000442480a3086a0a6c17486728147000442480a28127000442788f11092183435f8092817b1ff4000885f015a001c15a80bd18ba10b4015826b0d7e05ac4f681d8817b000442f8c5d0002217c08d811881470db405181350539028e002851b017a041c0518180815b00140df836d000e027416587210e461c040a780ad12e229f40a68b270d7a18fc402414f800200d442788f10d2a0cd40cb853906e231745398b82829317e44ac41478f1e0b243bb4145893e195433c413388c20136257804c811f023c099414381321b1a010c527004104ce09987b2827300243db88371001046600082d910920a6c08c819703420fea099c8370fd904be356815b0a2216e2095c2c3000104a64408000824b000404084ef14b9035602187ec811313741e98130800f001c029402f90be0002003c02f000e16ca017c089000e1eec3e68c57101e035431d81250fd212bc3b48889009a00bc06041258b1e18ec26088790ed218e4518411d942a270a045c30f0b75022604580070f761f3462b87e9060a2c541bc8089001604ca08bc865000103d62b4868c8117000407a808b0982217c003858f0f761f3462b879303aa022412581c881eb001c06ac7bb0f9a1ff418283b310f1001e0038052811f2a64180808e809f03540534007800e013c3dd8837101d031e1ed802b002a03d201bc4d3005200da003c001018e013c04582cd000e045c0148027066e138c4218af1168e01de32d8077023a10d409a411d8b522d3a08cc001086a0a8a08bc00101161eec02780c7000e099421d84d3022200de048842d18c600dc2878b1d0885044640787e9026e18ec33589251385001e0008273000e0994082c3db01eb000436381050bc5031e1b680c90002013c071808b059a0264132807f012210b430c84ab177e135c3b38457189a110a03fcc15169d017e00083db0a72137426a881b0956102c03f800e809f1eec04580c701c203d400080e10d5a0b3414b8115009e0004014802702c20cdc088404f8002038408a8297059a1ab4132804f08ae205c2b2869f0c8e19d42ed829f00b62a5c3f4404f8002099402780e1022a0a5c33081170a36017a08bc4b7102e11642b2841709fe149c3f4411580020a5c166885f0bf202ac00d811500520cdc49486c9079a0d8c1f7840e822b00042fc894f04c903d604580f380021ab41668297133609941ed85510956137422c800f0846178c1b18299072a0e4c0ad82a681cb248c04d40e186da032600487fc800f00042638161066e020c08a84dd161a001a063c00101160324356829701aa035c13280c709a6205c2b2850f0a2220ba06bc0010d5a0b34014816109c61b242df836281ab000414b82cd1336131c13283db0956116435584dc8193022c1b680a70191034e000809104c903263f4809f0ff9031e00082cd0bf214f43b585dd10fa00b41e68849124d02ae00082cd0bf21652053c001059a266c13283db0a72248c1b8409b8fb617dc3c9409980020b3401383370216167c1194091805610b45c14009800a0022047c00107fa2bc2045c053100a01643dd87cd18ae0c141bc8089014e2b6c1bb408986a21da202cc05900a5015e00084eb00ad01664028001059a0db43dd80590fd22c5404f84af0ffa222431f866b0016270c02680c1155a1a8c350821d0ca2203c2b2880d0d5a0a5c1cd85b50b76205c133815b01ea00ea02cc059106e005a02cc629101a01640388b5080b300041668629101a002c31f87fd182a23bc53e863d111a140c367883b069e026c236857109d205bc045805905661a544a540718002131c2b98363059a1b2402cc0010a7210b409a816b053d01460028a99056e2a5a020c001052e1ab4166804118ba2e7433d40478ffa03a40ea40098a4215b2002c2810003014c00082fb000a1e9c02c80010c761f343f4863900a1001602987a7098201c42c7800105f60014044831500b218ec46c844b1606023c0b9400580020bec00285cd001206fc044831511b2207c2258a4f06a6203c31d8a15104e20ec382804712ee25f2044c0010f9901c602987a701221e9c02980710ffa000417d800518260d3c2b787cd05de2364095851b091901c60298c1d0f4e022400082fb000a00040388cae812300043fe80e9023902260298059000218ec50a87db0f9a1ff460a83df14f101d6269842d0c3a19f2038c51b1441013e1ac8ab280630f9c018403f910e0afa000c053000215dc34f80590002013c171864b0c9a12dc01f4001809e0b8c02c800106da0024038869f142a1a842c088b3043a188c406861d18c600ec21680e503fd01c63238cb313be186c02581ed08250166004880e809701ec2b9803a80270b7c038400b8b020d64351400180a61e9c02582430ffa) (q (ReplayFast.packedGroup 6 0x274022884f06022a1c16b4041802a0104023c0010032000c003857b00ea1f343f48039807212bc43340398fd2203425788890071010600380150082011c3f4890f0ff9011e000857b109e14e416b404180061f3201cc63112b900d62098140802b005402940198002131c45b4015802a198400c8047004d0066003801518ba060c030850f01410056330809d0032011400a8035006f000404088f1109e1834180868d0a36317438484dc8033006400a80010102001c16887510026317201ac0350cc2009c0008007109e0c045738a87098500d600380190057000404084ef03a2136c29a8539079600b45bc819b0a7e11e200ac053002a00d400080bf005500d600a8661013a0114051800080571984013c09d008900560298015000e317400ec001092e060c2098517009610b423540138002060c0094015800e005400cc00d18b9005e00081970435003600381830f6a0034007401580020204427821f15ce00f429c84dd02960f3c29f401383ea1d4c35f8ae6801f001c0c182f9069e0da4351803b0aca0282006c001000e0c04573868d074e002e28d81848007000416d80070646002c14e805b122a1b9400780cb001a000c00a400d8002003c00386e50196002c16d8323053a016c48a800d0007018c001400f8002001c191800b122a018c0008013001d005600082db000e0c8c005829d075201cc3ad801502c6134c03d805d105600ec1288a4c802b0004007c0070646002c48a800e80270004005800706462454372836d013a1984006806300f900360058007015600041d482db06460a743ad802b00e60f4421483af02761b441f9400b8002001c00580630019003e071800105b60c8c1ae839305ce04ea005c0530002002c01a80070dca1fa41b6809d001e035429384b1000e0b8c31984c90fb20ef431d8050801f31740038013001b0004003836d0dca0064005c001000e1b9419187e90cc20274029804317a6060c62e400981ea0002003c007001201c400080090016003c00684630b3e03ac0878aeb002a0f74495401580022204006400f8002001c004800b056a00340d284631102167c40e8083003a003c1bd80b8801b001c004800b001a0404163810280170004004801500160694231888100b6178c1d88c6d0fd20bbc26784cd0aca146c25884548017002c00ac0010012072c05f8053012e015a004c00100720024003801500ee01fc03682b500b22d1c0068041002e18ec3358639106e009c01b811d026d01de3c582c90ee5009e00082651092009c271807715e101fe003876d05921e12036c001000e0ad400680150012016401c8b4701c6026400b836d0272034c03f40398072014a02fc7e5107e23ba01cc05900be00e4004808e80bf000413280270ce500e6000805900120db400680e301320994015843b00be00e4036807f106e14c201cc015001a00e422d826f001a038c0048007056a304c1a7839306021a3431d80ef06b2270c0608a7d0fc9017e3f6809f100101063bf82c90f2d002e006800b01fd006607b80b701f100260008007056a266c02082650012003406340098002010400382b5002a00644cd826507b6005c1b6814700be002429c837080bf00040208007002a00640a382b51336099400b836d0012017a020c015000e0064006801710660b2427d40198002003400a8007056a010400f80910032038c3038142812300040b189128033014c006836d002a04e4049401580a6000404880150b3e212400c808f88760034047803702221eea048c001002a167c4248337001a13840824015801a03fc00580530002003434a80190aa2001c15a899b0056005430080ff01220074158815700d21824052883700c9029600086950aa210b40528431017a169434b4091800202fc005c0f900a6249400580c1101d006600080a7001a038c1b68007056a02b405a859f013221240828b470032014c6598139012102d60028001014e02b4006801d06da03dc30082b109ee15bc0298181013e146c07c81570d2902b600080ad0b3e0bac42440ad800a0004006836d01ee02b42b78b4f00a6060404f851b01f21a541ea842d031902b60048052814f0004053859f03960c0402987fd154a1fa2053c00d013a0db407b80530c2202b2044c991000101f602180090fc9005e05a82c901a1003600b800d000e01c63c982c50f99011e0008081109e23c410c8bc0801b014c00b800700fa003400b809d005e00143dd88050fd21f3462b8305123e18fc31e84af124a11844a2883b04f60a44113827c801b00040068017000e02fc03e400d802e001c023800d01b20b1405a400d802e011c00680070e061f2404f87c4801b0004003810d056a020442788f10432042405c810b001a04945df801f011202ea006c001000e043442788f1021203ac04082b50ea2003408f4047802e011c06180ed1119011e0238071002e025e000809701471ff45e5884e80e301c4023c017008d025e003807d8f9a0b1c3bd40718002005c003885f00ae1f34163876d135a1dda02bc00100fa213c47880eb021206842d7802c802f005c0294041800213bc09040178082029c3308007002e028c022401780ae029c0038041012e1984079801701d1015e00080970082027406e8661008b010c3f440418002029c04b8007056a0a5c06b8057008a038402082651866) (ReplayFast.packedGroup 5 0x10f43898421004614a4067400397ba1824001800d00121fa2006c007030600340a0841300e206d2006c00d0007001c00180170c1219840324017807a060c04f82fd05f21834152807a801312c4293800705c6002434684c906320c5c54b8449004a1b143a086f902460e7c018400398ba000c00c80f9003a149c00b401d81f21184257800705c61a3409e80a1041a2224154804d14fe203a00bc007002e011428d852f009203dc2b2804b11fe0d9c0dc894c8033182433080650006001c00e800c802b0d7c0f980c2801312c4293800705c61a34264820d08920142001ca2b00063174304806480073174407800700020074052803d0306027c056802d05f201fc29a812c8003014c00a8003000e034421d8001004e188c31d87e90a4e12dc004868c8003000c0238000802b000c09580008007000c015801500d2001c01b857700fa1a7c323899300820242001c0010006005400c80f9095e2da45898945101e18ec4ad82588057005400080bb128e01a40158037802a251c04e8a2b008500ae00080070056146c269841311e6027c02d80ca8057005c02580490f6a07cc286861e8053239c094801f953a203a004c09d099603ec01286d30e821bac204806a800300ac00a809d0012000406a8acf0cc62cfa004c015000600ac60987c910021f941a9863b02650006001801500560104003803701a20024000802907a20f5c00f84f30c0e0314049806e80030054001800718260d3c01b800901a200ac000807300be243c05940738082252c29882b315ea04c2004c02b002a001c05380d100ae002407886230bc607041e8801700dd00de00a8003005603e407b890f16d100ae05a830100e600ac01b8007016a01b400a81250c0e02ba01bc01510b203da015c007016a027c03e8539005613741ed803680e7001c05a809f060201cc03e801500ae031c03486170d1a146c29084dd085a0f3c2c1400189560002069c59f000103462bd8000819b099400040cb819a0002063c21f0001030e526800081832bc400040bf961a000205dc0bf000102e66178000816f1dac00040b5909e0002039c8f1000101be0398000800b001403740af8d8e0002056c695000102ae0578000814f118c00040a5892e0002051c92b000102860028b94813f2b9c00040998d96000204bcae90001024e29e800081231d44000408f90d20002041c8ab00010206166800080ff020c000407d8102000203dc29b000101de150800080d70014035407186560002036c32d0001018e191800080c30a64000405d834e000202cc19f0001015e0d28000808b0b3c000404185a2000200ac0530082005400080070cc2))) (q (q (ReplayFast.packedGroup 4 0x345da8c690c460b1c3bf400d885a25ec28b400b800a000c00582b500060004003810d00ae227404b400b800e0ad40008063011e020c1ae8bd30276005455d8237086d002600580090fd5002e09f83fe8013149c54c807914d1001600280090982009c3e6880f1626249458a894512b6059a004c005001225440018001000e2d3c6598565159e002c60a84c704e6144c22a8473002d002e0318099018202e40668bd300b2015429c842908a900263f48003004618240028001000e1f343bd880f001225144ad863b001630543fe892d007d002e03a84c7013e0032002c00b000a009426080390f99002e304866100ca001c2ce800f0602027c005868c800b1fa4001802f0056009400089230f9a1dec3c9880d0fb616b44a28011000a193c2bf869e800b00cc36a86db0e1e1bb439a80050ed20ffa002c36f06e61a3405480fd000900ae3f480030c120094330800700ca060c00e803d01be0dd405583691739009601284c1004f001c031800103ba0302012c00306da1fa402780f30191008e003808f002b001c00a8063000202e4040835d17a605f455d82b2803b00d40388183036a00d2001c00300a500660ca80bd0a25005e073808a801b15cc126804a8007000c62e40098af212dc00382e3155a12642bb896b11120d4c0468235010a) (ReplayFast.packedGroup 3 0x2d22009c007000a179c05b81830026007443e81490b3a037c055802d04da019c04489891309005600380050fd2026c001851b0a5e1ff400e8017002a01dc05f855d029214fa00ac4a90002006c00285e7000e027c0388015133e01640a487e10b46175a00bc001000e021c00c8061002900460088002802b00142f3800700e201b404a4011800a179c08b400f8016009a006c0bf00ee14fc02e86dc8017000c00285e7022e039400f400580a6002c00280030002009c086800d001e039c00180d30602029c00080a3025213d405880210d19003e0018001005e0432006c001004e04340538007010e0ad402b8097005e)) (q (ReplayFast.packedGroup 2 0xc01480048003003c00580030b9a0014330801101361fa43e680010a4e001c34683190011001e00285e7000e02dc43e81490b3a177c136809f005a01640a280db00760da417c4001801e0014008800b0136000c00a8013000e00143f4809b00061a341808149001a00142f38001000e016c04384cf0aba) (ReplayFast.packedGroup 0 0x530002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434502 : (runProg 6 (evenMask 217) (s2434502,get4 s2434502 0) p2434502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h43 h44 h51 h54 h58 h59 h61 h64 h91 h122 h123 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u107 := (R u43 Z2170 43)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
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
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u60 := (R (R (R Z4155 u51 51) u115 115) u124 124)
  have u63 := (R (R (R Z4157 u51 51) u115 115) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2434502 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4143,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1057,(R (R Z1825 u44 44) u164 164),(R (R Z2694 u115 115) u124 124)⟩,⟨Z463,Z1269,(R u71 Z2003 71),(R u57 Z2926 57)⟩,⟨(R u70 Z661 70),Z1481,(R (R Z2299 u61 61) u173 173),Z3473⟩,⟨(R u65 Z830 65),Z1620,(R u63 (R u43 Z2401 43) 63),Z4030⟩⟩,⟨⟨(R u6 Z261 6),(R u7 Z1118 7),(R Z1875 u5 5),(R u54 Z2754 54)⟩,⟨Z532,(R (R Z1320 u89 89) u122 122),Z2045,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u7 Z700 7),Z1505,Z2332,Z3582⟩,⟨Z882,(R u1 Z1649 1),Z2466,Z4054⟩⟩,⟨⟨(R u1 Z373 1),(R u71 Z1156 71),(R u6 Z1918 6),(R u54 Z2776 54)⟩,⟨Z577,(R u60 Z1391 60),Z2117,Z3323⟩,⟨Z746,Z1526,Z2357,Z3670⟩,⟨Z963,Z1710,(R u57 Z2493 57),Z4088⟩⟩,⟨⟨Z431,Z1196,(R u7 Z1967 7),Z2859⟩,⟨Z618,(R Z1427 u124 124),(R u43 Z2188 43),Z3386⟩,⟨Z781,Z1563,Z2379,Z3825⟩,⟨Z1004,(R Z1743 u66 66),(R (R Z2590 u113 113) u118 118),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u54 (R u6 Z1073 6) 54),Z1839,Z2700⟩,⟨(R Z472 u66 66),Z1286,Z2016,Z3158⟩,⟨(R u70 Z670 70),Z1487,Z2306,Z3495⟩,⟨Z854,Z1628,(R (R Z2431 u107 107) u127 127),Z4036⟩⟩,⟨⟨(R u70 Z278 70),(R u7 Z1127 7),Z1883,(R u54 Z2758 54)⟩,⟨(R (R Z553 u44 44) u140 140),(R u123 (R u91 Z1358 91) 123),Z2054,Z3305⟩,⟨(R u71 Z714 71),Z1511,Z2337,Z3613⟩,⟨(R Z892 u66 66),(R u1 Z1659 1),Z2470,Z4058⟩⟩,⟨⟨(R u1 Z382 1),Z1170,(R u54 (R u6 Z1924 6) 54),(R u63 Z2808 63)⟩,⟨Z590,(R u60 Z1395 60),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3351⟩,⟨Z755,Z1531,Z2361,Z3742⟩,⟨(R Z977 u148 148),Z1720,(R u57 Z2506 57),Z4094⟩⟩,⟨⟨Z440,Z1204,(R u7 Z1974 7),Z2891⟩,⟨(R Z627 u69 69),(R (R Z1451 u61 61) u157 157),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3413⟩,⟨(R Z789 u72 72),(R u91 Z1572 91),Z2384,Z4015⟩,⟨Z1035,(R u43 Z1748 43),(R u60 Z2658 60),(R (R Z4117 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4156 u51 51) u115 115),Z161,Z161⟩,(R u70 Z1089 70),Z1849,(R u54 Z2707 54)⟩,⟨(R (R Z495 u3 3) u27 27),(R (R Z1294 u58 58) u154 154),Z2025,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨(R u70 Z677 70),Z1492,(R Z2324 u105 105),Z3517⟩,⟨Z863,Z1634,Z2437,Z4041⟩⟩,⟨⟨(R u7 Z296 7),(R u71 Z1142 71),Z1890,(R u54 Z2762 54)⟩,⟨Z562,(R u123 (R u91 Z1368 91) 123),(R u57 Z2070 57),(R (R Z3312 u124 124) u127 127)⟩,⟨(R u71 Z723 71),Z1516,Z2342,Z3637⟩,⟨Z899,Z1693,Z2479,Z4078⟩⟩,⟨⟨(R Z391 u137 137),(R Z1184 u8 8),(R u70 Z1940 70),(R u63 Z2821 63)⟩,⟨(R Z602 u5 5),(R u91 Z1404 91),Z2158,Z3373⟩,⟨(R Z763 u8 8),(R u63 Z1538 63),Z2366,Z3767⟩,⟨Z986,Z1725,(R u54 Z2548 54),Z4098⟩⟩,⟨⟨Z448,(R Z1214 u72 72),(R Z1979 u167 167),Z2903⟩,⟨(R u6 Z638 6),Z1457,Z2267,Z3427⟩,⟨(R u1 Z795 1),Z1590,(R u43 Z2389 43),Z4020⟩,⟨Z1043,(R (R (R Z1796 u67 67) u107 107) u115 115),(R u60 Z2664 60),Z4132⟩⟩⟩,⟨⟨⟨Z187,(R u70 Z1100 70),Z1860,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨(R u91 Z512 91),Z1312,(R Z2035 u8 8),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨(R u7 Z691 7),Z1497,(R (R Z2328 u105 105) u125 125),Z3545⟩,⟨Z875,Z1638,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4046⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1150 71),(R Z1901 u69 69),(R u54 Z2767 54)⟩,⟨Z569,Z1387,(R u57 (R u43 Z2078 43) 57),Z3318⟩,⟨(R u71 Z730 71),Z1520,Z2348,Z3645⟩,⟨(R u91 Z929 91),Z1699,Z2484,Z4083⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1190,(R Z1952 u118 118),(R (R Z2853 u115 115) u127 127)⟩,⟨Z610,Z1412,(R (R Z2166 u105 105) u122 122),Z3380⟩,⟨Z772,(R u63 Z1550 63),Z2371,Z3817⟩,⟨Z999,Z1733,(R (R Z2565 u58 58) u178 178),Z4106⟩⟩,⟨⟨Z454,(R u57 Z1226 57),(R u71 Z1994 71),(R Z2908 u118 118)⟩,⟨(R u6 Z648 6),(R (R Z1477 u89 89) u125 125),Z2276,Z3446⟩,⟨(R u1 Z808 1),(R (R Z1610 u64 64) u160 160),(R u43 Z2395 43),Z4025⟩,⟨(R Z1053 u69 69),Z1806,Z2685,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4145,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1060 6),Z1828,(R (R Z2695 u115 115) u124 124)⟩,⟨Z466,Z1272,(R u71 Z2004 71),(R u57 Z2927 57)⟩,⟨(R u70 Z664 70),Z1482,(R (R Z2301 u61 61) u173 173),Z3488⟩,⟨(R (R Z840 u89 89) u113 113),Z1623,Z2410,Z4032⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1120 7),Z1879,(R u54 Z2755 54)⟩,⟨Z538,(R Z1321 u122 122),Z2048,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u7 Z701 7),Z1508,Z2333,Z3586⟩,⟨Z884,(R u1 Z1650 1),Z2467,Z4055⟩⟩,⟨⟨(R u1 Z376 1),Z1158,(R u6 Z1920 6),(R u54 Z2777 54)⟩,⟨Z578,Z1392,Z2124,Z3325⟩,⟨Z749,Z1528,Z2358,Z3689⟩,⟨(R Z973 u148 148),(R Z1715 u2 2),(R u57 Z2496 57),Z4090⟩⟩,⟨⟨Z433,Z1198,(R u7 Z1968 7),(R u54 Z2862 54)⟩,⟨Z619,Z1428,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3388⟩,⟨Z784,(R u91 Z1565 91),Z2381,Z3854⟩,⟨(R Z1027 u5 5),(R Z1744 u66 66),(R (R (R Z2592 u113 113) u118 118) u122 122),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4151,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u54 (R u6 Z1076 6) 54),Z1842,(R u54 Z2703 54)⟩,⟨Z474,(R (R Z1291 u58 58) u154 154),Z2019,(R u54 Z3178 54)⟩,⟨(R u70 Z673 70),Z1488,Z2311,Z3500⟩,⟨Z856,Z1629,(R (R Z2433 u107 107) u127 127),Z4037⟩⟩,⟨⟨(R u70 Z279 70),(R u7 Z1129 7),Z1884,(R u54 Z2759 54)⟩,⟨Z554,(R u91 Z1365 91),(R Z2059 u72 72),Z3306⟩,⟨(R u71 Z717 71),Z1512,Z2339,Z3632⟩,⟨(R Z894 u66 66),(R u65 Z1670 65),Z2471,Z4059⟩⟩,⟨⟨(R u1 Z383 1),Z1174,(R u54 (R u6 Z1925 6) 54),(R u63 Z2814 63)⟩,⟨Z596,(R Z1396 u27 27),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3352⟩,⟨Z758,Z1532,Z2362,Z3746⟩,⟨Z978,Z1721,(R Z2511 u51 51),Z4095⟩⟩,⟨⟨(R Z442 u2 2),Z1207,(R u7 Z1976 7),Z2892⟩,⟨(R Z628 u69 69),(R (R Z1452 u61 61) u157 157),Z2260,Z3415⟩,⟨(R Z790 u72 72),(R Z1584 u127 127),(R u63 Z2385 63),Z4016⟩,⟨Z1037,(R u43 Z1751 43),Z2660,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4158,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1091 70),Z1850,Z2712⟩,⟨Z501,(R (R Z1295 u58 58) u154 154),Z2028,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨(R u70 Z679 70),Z1493,(R (R Z2325 u105 105) u125 125),Z3519⟩,⟨(R Z868 u2 2),Z1635,Z2439,(R (R Z4042 u51 51) u115 115)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u71 Z1144 71),Z1892,(R u54 Z2764 54)⟩,⟨Z565,(R u91 (R Z1369 u89 89) 91),(R u57 Z2072 57),(R (R Z3313 u124 124) u127 127)⟩,⟨(R u71 Z726 71),Z1517,Z2343,Z3641⟩,⟨(R (R (R Z924 u3 3) u27 27) u51 51),Z1695,Z2480,Z4079⟩⟩,⟨⟨(R u65 Z396 65),(R Z1186 u8 8),(R u70 Z1944 70),(R Z2829 u51 51)⟩,⟨(R Z604 u5 5),(R u91 Z1406 91),Z2161,Z3375⟩,⟨Z768,(R u63 Z1543 63),Z2367,Z3769⟩,⟨Z990,Z1727,Z2551,Z4100⟩⟩,⟨⟨Z450,(R Z1215 u72 72),(R u71 Z1988 71),Z2904⟩,⟨(R u6 Z642 6),Z1462,(R (R Z2270 u107 107) u124 124),Z3441⟩,⟨(R u1 Z798 1),Z1595,(R u63 Z2390 63),Z4021⟩,⟨Z1045,(R (R (R Z1797 u67 67) u107 107) u115 115),(R u60 Z2665 60),Z4133⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1105 u118 118),Z1863,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨(R (R Z522 u67 67) u107 107),(R (R Z1317 u89 89) u122 122),Z2038,(R (R Z3210 u118 118) u122 122)⟩,⟨(R u7 Z694 7),Z1499,Z2329,Z3546⟩,⟨Z876,Z1639,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4049⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1152 71),Z1905,(R u54 Z2768 54)⟩,⟨Z574,(R u60 Z1388 60),(R u57 (R u43 Z2080 43) 57),Z3319⟩,⟨(R u71 Z732 71),Z1522,Z2351,Z3651⟩,⟨(R u91 Z935 91),Z1701,Z2485,(R (R Z4084 u51 51) u115 115)⟩⟩,⟨⟨Z421,Z1191,Z1958,(R (R Z2854 u115 115) u127 127)⟩,⟨Z612,Z1413,(R (R Z2167 u105 105) u122 122),Z3382⟩,⟨Z775,(R Z1555 u27 27),Z2372,Z3818⟩,⟨Z1001,Z1736,Z2583,(R (R Z4107 u51 51) u115 115)⟩⟩,⟨⟨Z457,(R u57 Z1234 57),(R u71 Z1999 71),(R Z2909 u118 118)⟩,⟨(R u6 Z650 6),(R Z1478 u125 125),Z2280,Z3469⟩,⟨(R u1 Z811 1),(R (R Z1612 u64 64) u160 160),(R u63 Z2396 63),(R (R Z4026 u51 51) u115 115)⟩,⟨(R Z1054 u69 69),(R (R Z1820 u44 44) u164 164),Z2686,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4147 u51 51) u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1063 6),Z1833,(R (R Z2697 u115 115) u124 124)⟩,⟨(R Z468 u66 66),Z1275,Z2005,(R u57 Z2928 57)⟩,⟨(R u70 Z667 70),Z1485,(R (R Z2302 u61 61) u173 173),Z3489⟩,⟨Z845,Z1626,Z2412,Z4034⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u7 Z1124 7),Z1880,(R u54 Z2756 54)⟩,⟨(R (R Z551 u44 44) u140 140),(R u123 (R u91 Z1355 91) 123),Z2049,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u7 Z703 7),Z1509,Z2334,Z3602⟩,⟨Z886,(R u1 Z1653 1),Z2468,Z4056⟩⟩,⟨⟨(R u1 Z377 1),Z1163,(R u54 (R u6 Z1921 6) 54),(R u54 Z2778 54)⟩,⟨Z579,(R u60 Z1393 60),Z2126,Z3327⟩,⟨Z751,Z1529,Z2359,Z3690⟩,⟨(R Z975 u148 148),(R Z1716 u2 2),(R u57 Z2497 57),Z4091⟩⟩,⟨⟨Z434,Z1200,(R u7 Z1971 7),(R (R Z2884 u64 64) u184 184)⟩,⟨Z622,Z1431,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3390⟩,⟨(R Z786 u72 72),(R u91 Z1566 91),Z2382,Z3866⟩,⟨Z1032,(R Z1745 u66 66),(R (R Z2593 u118 118) u122 122),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4153 u51 51) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u54 (R u6 Z1077 6) 54),Z1847,(R u54 Z2704 54)⟩,⟨(R u43 Z478 43),(R (R Z1292 u58 58) u154 154),Z2022,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z674 70),Z1490,Z2317,Z3501⟩,⟨Z858,Z1632,(R (R Z2434 u107 107) u127 127),Z4039⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u7 Z1130 7),Z1886,(R u54 Z2760 54)⟩,⟨Z557,(R u123 (R u91 Z1366 91) 123),(R Z2060 u72 72),Z3310⟩,⟨(R u71 Z720 71),Z1513,Z2340,Z3633⟩,⟨(R Z896 u66 66),(R u65 Z1673 65),Z2476,Z4061⟩⟩,⟨⟨(R u1 Z385 1),Z1176,(R u70 Z1935 70),(R u63 Z2815 63)⟩,⟨Z599,(R u91 Z1402 91),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3353⟩,⟨(R Z760 u8 8),Z1533,Z2363,Z3749⟩,⟨Z981,Z1722,Z2541,(R (R Z4096 u51 51) u115 115)⟩⟩,⟨⟨(R Z443 u2 2),(R Z1210 u72 72),(R u7 Z1977 7),Z2895⟩,⟨Z633,(R (R Z1453 u61 61) u157 157),Z2262,Z3417⟩,⟨(R Z791 u72 72),Z1587,(R u43 Z2387 43),Z4018⟩,⟨Z1039,(R (R Z1769 u3 3) u51 51),(R u60 Z2661 60),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4160,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1095 70),Z1851,(R (R Z2726 u61 61) u181 181)⟩,⟨(R u91 Z503 91),Z1307,(R Z2033 u8 8),(R (R Z3207 u122 122) u125 125)⟩,⟨Z682,Z1494,(R Z2326 u125 125),Z3521⟩,⟨Z872,Z1636,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4043⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1146 71),Z1895,(R u54 Z2765 54)⟩,⟨Z566,Z1375,(R u57 Z2074 57),(R (R Z3315 u124 124) u127 127)⟩,⟨(R u71 Z727 71),Z1518,Z2345,Z3642⟩,⟨Z925,Z1696,Z2482,Z4081⟩⟩,⟨⟨(R u65 Z399 65),(R Z1187 u8 8),(R u70 Z1946 70),Z2835⟩,⟨Z607,(R u91 Z1407 91),(R (R Z2164 u105 105) u122 122),Z3376⟩,⟨Z769,(R u63 Z1544 63),Z2368,Z3773⟩,⟨Z995,Z1730,Z2557,Z4102⟩⟩,⟨⟨Z451,(R u57 Z1223 57),(R u71 Z1991 71),(R Z2906 u118 118)⟩,⟨(R u6 Z644 6),Z1468,(R (R Z2273 u107 107) u124 124),Z3443⟩,⟨(R u1 Z802 1),Z1601,(R u63 Z2392 63),Z4023⟩,⟨Z1048,(R (R (R Z1798 u67 67) u107 107) u115 115),Z2666,(R (R Z4134 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1110,Z1869,(R (R Z2750 u118 118) u125 125)⟩,⟨Z527,(R (R Z1318 u89 89) u122 122),Z2042,(R u63 Z3231 63)⟩,⟨(R u7 Z695 7),Z1500,Z2330,Z3550⟩,⟨Z878,(R u1 Z1644 1),Z2463,Z4050⟩⟩,⟨⟨Z368,(R u71 Z1153 71),(R u6 Z1909 6),(R u54 Z2770 54)⟩,⟨Z575,Z1389,(R u57 Z2081 57),Z3320⟩,⟨Z735,Z1523,Z2353,Z3661⟩,⟨(R (R Z947 u67 67) u115 115),Z1704,Z2486,Z4085⟩⟩,⟨⟨Z424,Z1193,(R u7 Z1962 7),(R (R Z2857 u115 115) u127 127)⟩,⟨Z613,Z1415,(R (R Z2168 u105 105) u122 122),Z3384⟩,⟨Z777,(R u91 Z1561 91),Z2374,Z3823⟩,⟨Z1002,(R Z1741 u66 66),(R (R (R Z2588 u113 113) u118 118) u122 122),Z4108⟩⟩,⟨⟨Z459,(R u57 Z1235 57),(R u71 Z2000 71),Z2910⟩,⟨(R u6 Z651 6),(R (R Z1479 u89 89) u125 125),Z2283,Z3470⟩,⟨(R u65 Z821 65),(R (R Z1613 u64 64) u160 160),(R u63 Z2398 63),Z4027⟩,⟨(R Z1055 u69 69),(R (R Z1823 u44 44) u164 164),Z2689,(R (R Z4141 u51 51) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4148,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u54 (R u6 Z1067 6) 54),Z1837,(R (R Z2698 u115 115) u124 124)⟩,⟨(R Z469 u66 66),Z1277,Z2011,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u70 Z668 70),Z1486,Z2304,Z3491⟩,⟨Z847,Z1627,(R (R Z2429 u107 107) u127 127),Z4035⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1126 7),Z1881,(R u54 Z2757 54)⟩,⟨(R (R Z552 u44 44) u140 140),(R u123 (R u91 Z1357 91) 123),Z2051,Z3304⟩,⟨(R u7 Z706 7),Z1510,Z2335,Z3610⟩,⟨Z889,(R u1 Z1656 1),Z2469,(R (R Z4057 u51 51) u115 115)⟩⟩,⟨⟨(R u1 Z379 1),Z1168,(R u6 Z1923 6),Z2806⟩,⟨Z580,(R u60 Z1394 60),Z2135,Z3328⟩,⟨Z752,Z1530,Z2360,Z3696⟩,⟨(R Z976 u148 148),(R Z1718 u2 2),(R u57 Z2505 57),Z4093⟩⟩,⟨⟨Z437,Z1202,(R u7 Z1973 7),Z2890⟩,⟨Z625,(R (R Z1450 u61 61) u157 157),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3412⟩,⟨(R Z787 u72 72),(R u91 Z1571 91),(R u43 Z2383 43),Z3868⟩,⟨Z1034,Z1746,Z2647,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4154 u51 51) u115 115),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1086 70),Z1848,(R u54 Z2706 54)⟩,⟨(R u43 Z481 43),(R (R Z1293 u58 58) u154 154),Z2023,Z3200⟩,⟨(R u70 Z676 70),Z1491,(R (R Z2323 u105 105) u125 125),Z3505⟩,⟨Z860,Z1633,Z2435,Z4040⟩⟩,⟨⟨(R u7 Z295 7),(R u71 Z1139 71),Z1889,(R u54 Z2761 54)⟩,⟨Z560,(R u123 (R u91 Z1367 91) 123),(R u57 (R u43 Z2067 43) 57),(R (R Z3311 u124 124) u127 127)⟩,⟨(R u71 Z721 71),Z1514,Z2341,Z3635⟩,⟨Z898,(R (R Z1687 u105 105) u113 113),Z2478,Z4077⟩⟩,⟨⟨(R u1 Z386 1),Z1181,(R u70 Z1938 70),(R u63 Z2820 63)⟩,⟨(R Z601 u5 5),(R u91 Z1403 91),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3372⟩,⟨(R Z761 u8 8),Z1534,Z2365,Z3756⟩,⟨Z984,Z1724,(R u54 Z2547 54),Z4097⟩⟩,⟨⟨(R Z446 u2 2),(R Z1212 u72 72),(R u7 Z1978 7),Z2902⟩,⟨(R u6 Z635 6),(R (R Z1454 u61 61) u157 157),Z2264,Z3422⟩,⟨Z792,Z1589,(R u63 (R u43 Z2388 43) 63),Z4019⟩,⟨Z1041,Z1773,(R u60 Z2662 60),Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4163,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1097 70),Z1852,Z2742⟩,⟨(R u91 Z506 91),Z1309,(R Z2034 u8 8),(R (R Z3208 u118 118) u125 125)⟩,⟨Z686,Z1496,(R (R Z2327 u105 105) u125 125),Z3524⟩,⟨Z873,Z1637,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4044⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1148 71),(R Z1900 u69 69),(R u54 Z2766 54)⟩,⟨Z568,Z1386,(R u57 (R u43 Z2076 43) 57),Z3317⟩,⟨(R u71 Z729 71),Z1519,Z2346,Z3644⟩,⟨(R u91 Z926 91),Z1698,Z2483,Z4082⟩⟩,⟨⟨(R u65 Z405 65),(R Z1189 u8 8),(R u70 Z1949 70),Z2836⟩,⟨Z609,(R u91 Z1409 91),(R Z2165 u105 105),Z3378⟩,⟨Z771,(R u63 Z1549 63),Z2369,Z3816⟩,⟨Z998,Z1731,(R u54 Z2560 54),Z4105⟩⟩,⟨⟨Z453,(R u57 Z1225 57),(R u71 Z1993 71),(R Z2907 u118 118)⟩,⟨(R u6 Z647 6),(R (R Z1476 u89 89) u125 125),(R (R Z2274 u107 107) u124 124),Z3445⟩,⟨(R u1 Z806 1),(R (R Z1609 u64 64) u160 160),(R u63 (R u43 Z2394 43) 63),Z4024⟩,⟨(R Z1051 u69 69),Z1799,(R u60 Z2667 60),Z4136⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u7 Z1116 7),(R Z1874 u5 5),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨Z528,(R (R Z1319 u89 89) u122 122),Z2043,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u7 Z697 7),Z1502,Z2331,Z3559⟩,⟨Z880,(R u1 Z1647 1),Z2464,Z4052⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z1155 71),(R u6 Z1912 6),(R u54 Z2771 54)⟩,⟨Z576,(R u60 Z1390 60),(R u57 Z2083 57),Z3321⟩,⟨Z739,Z1525,Z2356,Z3663⟩,⟨Z951,Z1707,Z2487,Z4086⟩⟩,⟨⟨Z425,Z1194,(R u7 Z1965 7),(R (R Z2858 u115 115) u127 127)⟩,⟨Z616,Z1418,(R Z2169 u122 122),Z3385⟩,⟨Z778,Z1562,Z2377,Z3824⟩,⟨Z1003,(R Z1742 u66 66),(R (R (R Z2589 u113 113) u118 118) u122 122),Z4109⟩⟩,⟨⟨Z460,(R Z1237 u27 27),(R u71 Z2002 71),(R Z2911 u118 118)⟩,⟨(R u6 Z653 6),(R (R Z1480 u89 89) u125 125),(R (R Z2297 u61 61) u173 173),Z3472⟩,⟨(R u65 Z824 65),Z1617,(R u63 (R u43 Z2399 43) 63),Z4028⟩,⟨(R Z1056 u69 69),(R (R Z1824 u44 44) u164 164),Z2692,Z4142⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434502 ok2434502)
