import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2466241 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (lf 129205167022243) (lf 125908377247941) (lf 136355080077480)) (node (node (lf 663569) (lf 12080021511) (lf 663569) (lf 663569)) (lf 12550824083) (lf 12396716465226540220432) (lf 62129856946257)) (node (node (lf 102815008776339) (lf 17046683672) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184553) (lf 121510733439131) (lf 140204243271870)) (node (node (lf 55528357437477) (lf 128658162139236) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211759) (lf 7181475939) (lf 3506485))) (node (node (node (lf 565253) (lf 3441021) (lf 565253) (lf 565253)) (lf 15906250925) (lf 58829979607107) (lf 1062978719843958954)) (node (node (lf 14161207443) (lf 917511) (lf 14161207443) (lf 14161207443)) (lf 31339772698647) (lf 14698569923) (lf 1859763)) (node (node (lf 12684894365) (lf 116560312827956) (lf 12684894365) (lf 12684894365)) (lf 105015911276699) (lf 68725718605901) (lf 3195139)) (node (lf 1368103) (lf 140200686117023) (lf 57731139018789) (lf 3547567))) (node (node (node (lf 368657) (lf 11275378728) (lf 368657) (lf 368657)) (lf 11745452199) (lf 1679437) (lf 68727060930605)) (node (node (lf 810733704834072708) (lf 12482723857) (lf 810733704834072708) (lf 810733704834072708)) (lf 9076653869361651826838) (lf 990910679573217428) (lf 136905708208312)) (node (node (lf 10671579287) (lf 138550679928886) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 14832803997) (lf 3162383)) (node (lf 1384489) (lf 35738356162593) (lf 1044961022799544484) (lf 3539285))) (node (node (node (lf 647185) (lf 15704563818) (lf 647185) (lf 647185)) (lf 3959857203) (lf 1695823) (lf 7584211051)) (node (node (lf 13745439023113) (lf 16912449553) (lf 13745439023113) (lf 13745439023113)) (lf 31339638497305) (lf 8120901717) (lf 139104127525053)) (node (node (lf 6644080675) (lf 136352327729216) (lf 6644080675) (lf 6644080675)) (lf 106115557138589) (lf 140202699612367) (lf 3227941)) (node (lf 8560118005452542083208) (lf 13624713411) (lf 7584161833) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (lf 1053944579064422562) (lf 8412670172895966150788) (lf 59930565173291)) (node (node (lf 1712273) (lf 12482723847) (lf 1712273) (lf 1712273)) (lf 11363464596172608782372) (lf 696403) (lf 7583965233)) (node (node (lf 837756402579759250) (lf 105564391079976) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115755) (lf 122610245001371) (lf 8523849849)) (node (node (lf 88255274378863047984037892) (lf 139653278580836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148511) (lf 811043) (lf 3424567))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (lf 8707709976289488486564) (lf 120410416455883) (lf 68727060930667)) (node (node (lf 1220629) (lf 16912449543) (lf 1220629) (lf 1220629)) (lf 11437260579666835947558) (lf 48933972369477) (lf 16712130743)) (node (node (lf 14832607389) (lf 12080513076) (lf 14832607389) (lf 14832607389)) (lf 855787295844221082) (lf 12839492372788972978204) (lf 3326211)) (node (lf 3154452519) (lf 140200551866543) (lf 13134568224772871192612) (lf 3375433))) (node (node (node (lf 1286289) (lf 12214902838) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 6241755205) (lf 130307900350637)) (node (node (lf 1237015) (lf 14227767313) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 188022797303890) (lf 8389615723)) (node (node (lf 14966579351) (lf 119859250413626) (lf 14966579351) (lf 14966579351)) (lf 68723839311917) (lf 139103053717661) (lf 3326223)) (node (lf 89464347826477860678582280) (lf 106115691389089) (lf 196819964199010) (lf 3473751))) (node (node (node (lf 1433745) (lf 16644087928) (lf 1433745) (lf 1433745)) (lf 3691405331) (lf 7449731147) (lf 7584210991)) (node (node (lf 84628054252200188107194376) (lf 11274616856) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524816023593) (lf 16711885013) (lf 139104060407996)) (node (node (lf 6644129827) (lf 125358553464916) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 14967087265) (lf 3457321)) (node (lf 58827831877675) (lf 1613893) (lf 66528037642341) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 1477237858288402500) (lf 131407546245323)) (node (node (lf 3422773267) (lf 14227767303) (lf 3422773267) (lf 3422773267)) (lf 103916265447603) (lf 745555) (lf 811091)) (node (node (lf 4093878293) (lf 128654135607336) (lf 4093878293) (lf 4093878293)) (lf 94905178124557991190806554) (lf 999920078253867162) (lf 8523817025)) (node (node (lf 125905692565667) (lf 139653681234026) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405495) (lf 15369789635) (lf 3359035))) (node (node (node (lf 319495) (lf 1089543) (lf 319495) (lf 319495)) (lf 7449468971) (lf 129207314784459) (lf 59930565189709)) (node (node (lf 29139004497941) (lf 196625) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579116744491030) (lf 12544182333624451366932) (lf 8120901689)) (node (node (lf 2080595991) (lf 102266795671606) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 14832853149) (lf 3482023)) (node (lf 96218610196643) (lf 7084410014100092207262) (lf 128108474425509) (lf 3244363))) (node (node (node (lf 1417349) (lf 12885991488) (lf 1417349) (lf 1417349)) (lf 35737416605737) (lf 14832738507) (lf 139104127590573)) (node (node (lf 30238650327059) (lf 15301640209) (lf 30238650327059) (lf 30238650327059)) (lf 35737953558553) (lf 188022797254678) (lf 8523833435)) (node (node (lf 35736342749209) (lf 136351925076026) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 8523604059) (lf 3473689)) (node (lf 128104447402149) (lf 869299194305118368) (lf 196819964149798) (lf 3440987))) (node (node (node (lf 1695879) (lf 17046741118) (lf 1695879) (lf 1695879)) (lf 12282405043) (lf 16040730831) (lf 8523735119)) (node (node (lf 50031738740763) (lf 12885426200) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974313) (lf 52233044189211) (lf 8523735103)) (node (node (lf 11476983971) (lf 138552693194836) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697948) (lf 122060556402896) (lf 3195179)) (node (lf 102816082665643) (lf 5704884293) (lf 7047258153) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 12684992683) (lf 1663051) (lf 131407411765419)) (node (node (lf 12013707411) (lf 15301640199) (lf 12013707411) (lf 12013707411)) (lf 828761849185206420) (lf 6107586579) (lf 2023651)) (node (node (lf 10537361557) (lf 139649252048936) (lf 10537361557) (lf 10537361557)) (lf 103916399648939) (lf 1810525) (lf 8389533761)) (node (node (lf 125906229469349) (lf 138555109113976) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372719) (lf 1053967672365564066) (lf 3522875))) (node (node (node (lf 1630343) (lf 1187973) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 129207314768067) (lf 68727060930661)) (node (node (lf 99516339626131) (lf 12080021521) (lf 99516339626131) (lf 99516339626131)) (lf 7010591510958326464662) (lf 121510330785941) (lf 136905775325369)) (node (node (lf 10805829787) (lf 125356540198966) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 139103053766861) (lf 3178765)) (node (lf 783718705347707014) (lf 9371810785588483047582) (lf 128108474179749) (lf 3391829))) (node (node (node (lf 1679533) (lf 14630821978) (lf 1679533) (lf 1679533)) (lf 106114751766697) (lf 15906513101) (lf 1135037413930401964)) (node (node (lf 86871553228934) (lf 917521) (lf 86871553228934) (lf 86871553228934)) (lf 66524279136281) (lf 5973385241) (lf 8255135803)) (node (node (lf 12953329823) (lf 119859653066816) (lf 12953329823) (lf 12953329823)) (lf 139100906021045) (lf 17114587355) (lf 3408159)) (node (lf 128105521160357) (lf 5033730115) (lf 860261) (lf 3514795))) (node (node (node (lf 927837191354318982) (lf 196615) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550856883) (lf 16040845519) (lf 139654017663150)) (node (node (lf 120407194837147) (lf 15704342552) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297257) (lf 104576584816600607743361050) (lf 140204310388927)) (node (node (lf 1351717) (lf 14630649946) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 122060287901856) (lf 3375413)) (node (lf 129205167038635) (lf 97926681115943859833552900) (lf 8121032745) (lf 3457387))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424627) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 837765199746654370) (lf 954875284410613892) (lf 16644907176)) (node (node (lf 1187977) (lf 12080701492) (lf 1187977) (lf 1187977)) (lf 6863008549520194945170) (lf 14027448525) (lf 7584211025)) (node (node (lf 120407194820755) (lf 98967321215016) (lf 120407194820755) (lf 120407194820755)) (lf 864792845495992488) (lf 121510733373595) (lf 140204243140798)) (node (node (lf 55528894308389) (lf 15301738596) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211743) (lf 6778806307) (lf 3522869))) (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 12175328513094859710530) (lf 1071985919098699946)) (node (node (lf 12013756563) (lf 1106032) (lf 12013756563) (lf 12013756563)) (lf 34638307680279) (lf 14698569875) (lf 1728691)) (node (node (lf 14832378013) (lf 119858847760436) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 68725718605853) (lf 3219847)) (node (lf 30239321546787) (lf 105015911309487) (lf 13134568226422340206660) (lf 3457347))) (node (node (node (lf 630801) (lf 12080021509) (lf 630801) (lf 630801)) (lf 12819226795) (lf 5167996997) (lf 68726792429645)) (node (node (lf 954848892909928580) (lf 12483436602) (lf 954848892909928580) (lf 954848892909928580)) (lf 9076653868811560468630) (lf 972894631594852500) (lf 1121531562716496056)) (node (node (lf 12819095707) (lf 139650191573046) (lf 12819095707) (lf 12819095707)) (lf 35738221977645) (lf 16980353229) (lf 3211535)) (node (lf 89462576903014139050622984) (lf 106115691421881) (lf 1062975421309026468) (lf 3359063))) (node (node (node (lf 647199) (lf 917509) (lf 647199) (lf 647199)) (lf 3557187603) (lf 5436465227) (lf 69826572574827)) (node (node (lf 84628054252200188107210772) (lf 16912621692) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279119913) (lf 5973385241) (lf 16980476124)) (node (node (lf 3422871587) (lf 138551351017536) (lf 3422871587) (lf 3422871587)) (lf 139101174472885) (lf 140202699612319) (lf 3375401)) (node (lf 8560118009301034123400) (lf 15235326147) (lf 991337) (lf 3506533)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 1026937276964839556) (lf 109412288176133265261609034)) (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608782356) (lf 6107603027) (lf 1007715)) (node (node (lf 981871590655615122) (lf 116559507521576) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665770) (lf 120410684874907) (lf 8523849841)) (node (node (lf 95119098552483) (lf 15704391786) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 7181459523) (lf 3473719))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 129206509478091) (lf 62129722712141)) (node (node (lf 29138736029715) (lf 16912539772) (lf 29138736029715) (lf 29138736029715)) (lf 11437260579666835947542) (lf 51133264076869) (lf 17114783927)) (node (node (lf 8117414157133615939732) (lf 136351522422836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 14832853205) (lf 3350935)) (node (lf 3691323431) (lf 140200551866527) (lf 13134568226422339960868) (lf 3408201))) (node (node (node (lf 1417361) (lf 12482723845) (lf 1417361) (lf 1417361)) (lf 16040583343) (lf 7315497029) (lf 139104127639757)) (node (node (lf 1677910035) (lf 14228267092) (lf 1677910035) (lf 1677910035)) (lf 31339772813337) (lf 1540282755513466902) (lf 8389615707)) (node (node (lf 14966841503) (lf 125356808634426) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 9298154428528259072156) (lf 3490067)) (node (lf 89464347826477860678565896) (lf 106115557171377) (lf 1612349146718289958) (lf 3490135))) (node (node (node (lf 1695889) (lf 16912449541) (lf 1695889) (lf 1695889)) (lf 3959840803) (lf 7449862223) (lf 8523735147)) (node (node (lf 1269787) (lf 12080021528) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 16644776148) (lf 139104060407996)) (node (node (lf 11208532131) (lf 128657088397396) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 14967054497) (lf 3506473)) (node (lf 58827831894059) (lf 5704818755) (lf 7584161893) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (lf 90673421238059478307651620) (lf 1477237858288304136) (lf 131407546245291)) (node (node (lf 82814444134824463330082835) (lf 14228185172) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103915996881045) (lf 680003) (lf 811059)) (node (node (lf 6241361941) (lf 11275206696) (lf 6241361941) (lf 6241361941)) (lf 105016045559987) (lf 999920078253801626) (lf 8523751489)) (node (node (lf 125906229436579) (lf 16643981424) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405487) (lf 15369789603) (lf 3391803))) (node (node (node (lf 1122439) (lf 1106053) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 120410416439491) (lf 59930565189677)) (node (node (lf 46731190542357) (lf 1187864) (lf 46731190542357) (lf 46731190542357)) (lf 105015777091763) (lf 12544200348022960848916) (lf 1693419987324829752)) (node (node (lf 4228112407) (lf 105565330604086) (lf 4228112407) (lf 4228112407)) (lf 35738222026805) (lf 121510733455565) (lf 3514795)) (node (lf 100616656707747) (lf 9371810785588751548590) (lf 130307497681093) (lf 3342667))) (node (node (node (lf 1679493) (lf 14227767301) (lf 1679493) (lf 1679493)) (lf 62126769446953) (lf 15906480331) (lf 1135037413930598604)) (node (node (lf 2080563219) (lf 15302008932) (lf 2080563219) (lf 2080563219)) (lf 66524816023607) (lf 1777753) (lf 8523833403)) (node (node (lf 35736342732825) (lf 138550948364346) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 6376087583) (lf 3490073)) (node (lf 128104984289447) (lf 869299194305052832) (lf 1908841) (lf 3490139))) (node (node (node (lf 1433759) (lf 1187847) (lf 1433759) (lf 1433759)) (lf 12550840499) (lf 14966972619) (lf 140203773485263)) (node (node (lf 50031738707987) (lf 14227767320) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297269) (lf 51133398278171) (lf 8523604031)) (node (node (lf 12013854883) (lf 139652204838996) (lf 12013854883) (lf 12013854883)) (lf 9298023808194401632412) (lf 999920078052524192) (lf 3244331)) (node (lf 129204361732267) (lf 6778626117) (lf 8121098345) (lf 3359083)))) (node (node (node (node (lf 73733) (lf 3375485) (lf 73733) (lf 73733)) (lf 15906218155) (lf 50033081294923) (lf 1071986469458690250)) (node (node (lf 14161191059) (lf 15301927012) (lf 14161191059) (lf 14161191059)) (lf 846776247694688404) (lf 14698586323) (lf 2023635)) (node (node (lf 12684861595) (lf 100067638165556) (lf 12684861595) (lf 12684861595)) (lf 103916399648923) (lf 51133398294605) (lf 8121098305)) (node (node (lf 125906229502117) (lf 139654620758136) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372703) (lf 1876069) (lf 3211583))) (node (node (node (lf 2751668233) (lf 196613) (lf 2751668233) (lf 2751668233)) (lf 11879702695) (lf 981897982156300482) (lf 62129722662989)) (node (node (lf 117108525670547) (lf 12080783412) (lf 117108525670547) (lf 117108525670547)) (lf 9076653869361651925158) (lf 119311307415701) (lf 136904835801273)) (node (node (lf 10805829783) (lf 128655075131446) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 139103053766813) (lf 3195149)) (node (lf 819747502366670982) (lf 9371806279240076607646) (lf 130307497435301) (lf 3424597))) (node (node (node (lf 918828892453732484) (lf 15301640197) (lf 918828892453732484) (lf 918828892453732484)) (lf 797232803100295312) (lf 14832738501) (lf 9298226494919463764140)) (node (node (lf 100065692762246) (lf 1187952) (lf 100065692762246) (lf 100065692762246)) (lf 35737953542185) (lf 991321) (lf 2072701)) (node (node (lf 12953329821) (lf 125357211287616) (lf 12953329821) (lf 12953329821)) (lf 139100906021037) (lf 14967070879) (lf 3490079)) (node (lf 6789194545579406164104) (lf 6644392003) (lf 7047258153) (lf 3375461))) (node (node (node (lf 1187857) (lf 1105944) (lf 1187857) (lf 1187857)) (lf 12282388643) (lf 8781650092566125297862) (lf 131407344681134)) (node (node (lf 102814874558611) (lf 917528) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703145) (lf 104576584825607806998102042) (lf 140204310257855)) (node (node (lf 29139809902627) (lf 136354072559706) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244535) (lf 120960776274080) (lf 3391797)) (node (lf 102816082649251) (lf 117111747289283) (lf 136904835899561) (lf 3285391))))) (node (node (node (node (node (lf 1204357) (lf 3473779) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 1026932878448541828) (lf 1925227)) (node (node (lf 1319057) (lf 12214255623) (lf 1319057) (lf 1319057)) (lf 1482805) (lf 114912791199888) (lf 7584210993)) (node (node (lf 120409073901723) (lf 100066832859176) (lf 120409073901723) (lf 120409073901723)) (lf 1116998273120764072) (lf 122610245066955) (lf 140203706269886)) (node (node (lf 55528894341157) (lf 136354743648356) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956087) (lf 876643) (lf 3359031))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (lf 15906218149) (lf 12175328519692063703115) (lf 1941613)) (node (node (lf 14161240211) (lf 16643981319) (lf 14161240211) (lf 14161240211)) (lf 30239992635415) (lf 981901281160872082) (lf 135255098540210)) (node (node (lf 12684861589) (lf 125356405981236) (lf 12684861589) (lf 12684861589)) (lf 102816351084699) (lf 68725718556749) (lf 3227907)) (node (lf 2751782947) (lf 105015911309471) (lf 13134568226422340206628) (lf 3490115))) (node (node (node (lf 368669) (lf 12080685108) (lf 368669) (lf 368669)) (lf 16040452267) (lf 5436448837) (lf 139104127639781)) (node (node (lf 954862087049461892) (lf 12885426193) (lf 954862087049461892) (lf 954862087049461892)) (lf 1515577) (lf 990909030104334484) (lf 136904768684216)) (node (node (lf 14966579355) (lf 105565599039546) (lf 14966579355) (lf 14966579355)) (lf 35738221977629) (lf 16980353181) (lf 3244303)) (node (lf 89464347826477860678582308) (lf 106115691421873) (lf 1062977070777794724) (lf 3408215))) (node (node (node (lf 9961593105864873607174) (lf 1089648) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959873587) (lf 6376005711) (lf 8523751535)) (node (node (lf 84628054252196339615170568) (lf 17046683665) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279119897) (lf 66526426865689) (lf 16980476092)) (node (node (lf 6644097059) (lf 139650862661696) (lf 6644097059) (lf 6644097059)) (lf 139101174472877) (lf 1144036915530023070) (lf 3408169)) (node (lf 8560118009301034107016) (lf 14161633475) (lf 8121032745) (lf 3539301)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (lf 3020251173) (lf 13356253318) (lf 109412288176133265261609002)) (node (node (lf 3422724115) (lf 12885426183) (lf 3422724115) (lf 3422724115)) (lf 11363446580124630417428) (lf 5704933443) (lf 1007699)) (node (node (lf 1286173) (lf 119858042454056) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665754) (lf 999920078253867210) (lf 8523849793)) (node (node (lf 99517145063587) (lf 136355146301546) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705567) (lf 7181459491) (lf 3506487))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (lf 3288719403) (lf 120410282221763) (lf 62129722712109)) (node (node (lf 46730922074131) (lf 17046683655) (lf 46730922074131) (lf 46730922074131)) (lf 11437233557518980268054) (lf 12544200349672429731908) (lf 139654621749430)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 846779546229620890) (lf 14832853197) (lf 3416479)) (node (lf 3691307043) (lf 140200551833775) (lf 130307766132963) (lf 3457353))) (node (node (node (lf 1679505) (lf 12483338298) (lf 1679505) (lf 1679505)) (lf 8781505959783715651750) (lf 14027432139) (lf 139104127639725)) (node (node (lf 2080579607) (lf 14630469649) (lf 2080579607) (lf 2080579607)) (lf 66524279136309) (lf 188022394601494) (lf 8389615675)) (node (node (lf 8191210140627843104918) (lf 128655343566906) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187765) (lf 1826911) (lf 3375385)) (node (lf 97318121824421) (lf 106115557171361) (lf 196819561496614) (lf 3539287))) (node (node (node (lf 1302663) (lf 16912523388) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 14027448523) (lf 7449960527)) (node (node (lf 50031738724379) (lf 12214255640) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 1794139) (lf 2089087)) (node (node (lf 11476967587) (lf 14227996756) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 14832836817) (lf 3522857)) (node (lf 58827831861283) (lf 6778560579) (lf 62129454227497) (lf 3457383)))) (node (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 1477237858288402440) (lf 130307900137643)) (node (node (lf 10134659219) (lf 14630469639) (lf 10134659219) (lf 10134659219)) (lf 846777897163571364) (lf 679955) (lf 679987)) (node (node (lf 6241624093) (lf 136350717116456) (lf 6241624093) (lf 6241624093)) (lf 105016045559979) (lf 990912328639266970) (lf 8389599345)) (node (node (lf 99517413531813) (lf 16912449648) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 15772442819) (lf 3440955))) (node (node (node (lf 1237127) (lf 1187845) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 129206509461699) (lf 68726792478797)) (node (node (lf 46732801155093) (lf 11274616849) (lf 46732801155093) (lf 46732801155093)) (lf 105015642841255) (lf 12544200349672429617172) (lf 136905775456473)) (node (node (lf 6375596055) (lf 116560447045686) (lf 6375596055) (lf 6375596055)) (lf 35738222026797) (lf 139103053766869) (lf 3547567)) (node (lf 100617059377319) (lf 9371810785588751548574) (lf 130307766132933) (lf 3342673))) (node (node (node (lf 1417373) (lf 14228168788) (lf 1417373) (lf 1417373)) (lf 106114751783085) (lf 14027432133) (lf 1135037413930598572)) (node (node (lf 3691175955) (lf 15704342545) (lf 3691175955) (lf 3691175955)) (lf 31339772715033) (lf 729173) (lf 8255266907)) (node (node (lf 10625612834976808796176) (lf 139650460008506) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 103916399665325) (lf 12913288357382577569822) (lf 3522841)) (node (lf 128105521160359) (lf 869299194036617376) (lf 7584161893) (lf 3342685))) (node (node (node (lf 1695903) (lf 1105937) (lf 1695903) (lf 1695903)) (lf 12148170915) (lf 16040714443) (lf 140203773485231)) (node (node (lf 10404224882845128286226) (lf 14630469656) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288719529) (lf 104576584825608357357961290) (lf 14093884496544365527102)) (node (node (lf 12013887651) (lf 125358956118106) (lf 12013887651) (lf 12013887651)) (lf 9298010295745849426076) (lf 122060556402848) (lf 3457325)) (node (lf 102815948431523) (lf 6778691653) (lf 66528037642281) (lf 3391851)))) (node (node (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (lf 11879686309) (lf 58829979623499) (lf 1071986469458690218)) (node (node (lf 10403111059) (lf 15704342535) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 14295916739) (lf 2023603)) (node (node (lf 14832345243) (lf 102266661453876) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 68725718605909) (lf 3162371)) (node (node (lf 6641602578041397330052) (lf 139654889193596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117047) (lf 55531981545509) (lf 3277119))) (node (node (node (lf 79174032212100) (lf 1089560) (lf 79174032212100) (lf 79174032212100)) (lf 12819243183) (lf 1053955576194228418) (lf 62129722662957)) (node (node (lf 117110136283283) (lf 12214255633) (lf 117110136283283) (lf 117110136283283)) (lf 9076653869361651925142) (lf 121510330671253) (lf 136905708339416)) (node (node (lf 12819112095) (lf 12214730806) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 14832804045) (lf 3244301)) (node (lf 819750800968704134) (lf 1581121) (lf 1062977070778040516) (lf 3473749))) (node (node (node (lf 253969) (lf 15301910628) (lf 253969) (lf 253969)) (lf 1466419) (lf 15906480325) (lf 1135037413527748780)) (node (node (lf 100066162565254) (lf 16643981329) (lf 100066162565254) (lf 100066162565254)) (lf 35737953542169) (lf 729113) (lf 8389501021)) (node (node (lf 864779649745649808) (lf 128655746220096) (lf 864779649745649808) (lf 864779649745649808)) (lf 139100906021021) (lf 17114587343) (lf 3178785)) (node (lf 8560118009301034123428) (lf 11880144581317376901187) (lf 8121098345) (lf 3391845))) (node (node (node (lf 139273) (lf 11274616839) (lf 139273) (lf 139273)) (lf 12282388627) (lf 1712209) (lf 139654017433774)) (node (node (lf 120407060603027) (lf 16643981336) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184565) (lf 122610379350219) (lf 140203773386943)) (node (node (lf 55528894275619) (lf 138553095848026) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244511) (lf 1859683) (lf 3424565)) (node (lf 129204361715875) (lf 125907840311491) (lf 16644907236) (lf 3482023))))) (node (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (lf 1053944579064430763) (lf 1026937276495052932) (lf 59930565173323)) (node (node (lf 1450129) (lf 12214919222) (lf 1450129) (lf 1450129)) (lf 31339638464533) (lf 1728595) (lf 7584194641)) (node (node (lf 120409073868947) (lf 102265856147496) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 122610245066907) (lf 1148553160883421374)) (node (node (lf 88253503491431971867082756) (lf 138553766936676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576148527) (lf 811075) (lf 3408183))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (lf 15906349229) (lf 113813212455107) (lf 62129722712165)) (node (node (lf 7748434236364146507923) (lf 16644104312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638307581975) (lf 1744981) (lf 17114800375)) (node (node (lf 14832345237) (lf 128654940913716) (lf 14832345237) (lf 14832345237)) (lf 855787295844221098) (lf 68725718556701) (lf 3260675)) (node (lf 30239724216359) (lf 140200551866551) (lf 13134550210374361710628) (lf 3195205))) (node (node (node (lf 9887797121271134814212) (lf 12214255621) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 6241787981) (lf 130307900350669)) (node (node (lf 954862087519248516) (lf 12886089792) (lf 954862087519248516) (lf 954862087519248516)) (lf 35737953558581) (lf 990910679573102740) (lf 8523849851)) (node (node (lf 12819095703) (lf 116560715481146) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 139103053717709) (lf 3260687)) (node (lf 89464347826474012186542088) (lf 106115691421857) (lf 7449944103) (lf 3424599))) (node (node (node (lf 1302673) (lf 16643981317) (lf 1302673) (lf 1302673)) (lf 3691405347) (lf 6375989323) (lf 7584211023)) (node (node (lf 84628054252200188107210760) (lf 17046839422) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953443865) (lf 8120901657) (lf 16980345020)) (node (node (lf 3422904355) (lf 119860995244116) (lf 3422904355) (lf 3422904355)) (lf 139101174472861) (lf 14967087321) (lf 3424553)) (node (lf 1400875) (lf 8338874188302428700867) (lf 860201) (lf 3359079)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (lf 4094009387) (lf 13826056326) (lf 131407546245347)) (node (node (lf 3422740499) (lf 12886007872) (lf 3422740499) (lf 3422740499)) (lf 11363464596172608667668) (lf 5704933395) (lf 1007667)) (node (node (lf 6241394717) (lf 125355600674856) (lf 6241394717) (lf 6241394717)) (lf 94905178115550791936065562) (lf 8191345281055680184474) (lf 8523817073)) (node (node (lf 125905424130211) (lf 138554169589866) (lf 125905424130211) (lf 125905424130211)) (lf 96114251527134608856825886) (lf 15772459235) (lf 3522871))) (node (node (node (lf 188423) (lf 1105925) (lf 188423) (lf 188423)) (lf 4228243499) (lf 129206375243971) (lf 68726792478821)) (node (node (lf 46732801122323) (lf 17046757502) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579666835849238) (lf 12544200349672429731860) (lf 2039929)) (node (node (lf 4228128799) (lf 139650057355316) (lf 4228128799) (lf 4228128799)) (lf 855786745484361882) (lf 16980353243) (lf 3449251)) (node (lf 3691372583) (lf 140200551833759) (lf 128108474425541) (lf 3490121))) (node (node (node (lf 1286277) (lf 12885426181) (lf 1286277) (lf 1286277)) (lf 1450033) (lf 13758980293) (lf 139104127590605)) (node (node (lf 3691192343) (lf 14630920282) (lf 3691192343) (lf 3691192343)) (lf 35737953558569) (lf 188022797303830) (lf 8523833451)) (node (node (lf 1318945) (lf 12483166266) (lf 1318945) (lf 1318945)) (lf 106115557187757) (lf 6376087631) (lf 3408153)) (node (lf 101716168335525) (lf 869299194305118384) (lf 196819964198950) (lf 3391835))) (node (node (node (lf 1433735) (lf 17046683653) (lf 1433735) (lf 1433735)) (lf 92484965266054652776169490) (lf 14966989007) (lf 7449960495)) (node (node (lf 32437673615379) (lf 12482723864) (lf 32437673615379) (lf 32437673615379)) (lf 106115288719541) (lf 52233044189259) (lf 8523735135)) (node (node (lf 12013838499) (lf 136353669906516) (lf 12013838499) (lf 12013838499)) (lf 9298023808194401697964) (lf 14832836769) (lf 3162411)) (node (lf 10994736874783114616866) (lf 55531042021443) (lf 66527500738601) (lf 3506535)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611234469) (lf 12101532535098593280008) (lf 131407411962027)) (node (node (lf 10403094675) (lf 14630838362) (lf 10403094675) (lf 10403094675)) (lf 846777897163571348) (lf 6107586627) (lf 1666398938913718322)) (node (node (lf 10805813403) (lf 138549740404776) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 999919527894007962) (lf 8389599297)) (node (node (lf 125905692598437) (lf 17046683760) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117051) (lf 15772442787) (lf 3506491))) (node (node (node (lf 1368199) (lf 1089553) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 129207314800843) (lf 68726792478765)) (node (node (lf 46732801187861) (lf 11275477032) (lf 46732801187861) (lf 46732801187861)) (lf 105015642742935) (lf 119311307530437) (lf 136905775456441)) (node (node (lf 86441664369572614550798358) (lf 119858981978166) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311931) (lf 121510733455517) (lf 3383707)) (node (lf 100617059360931) (lf 9371810785588751483038) (lf 130307766132901) (lf 3375445))) (node (node (node (lf 1679517) (lf 14630469637) (lf 1679517) (lf 1679517)) (lf 106114751783081) (lf 14832771277) (lf 1067481769849749676)) (node (node (lf 3691241495) (lf 15704662122) (lf 3691241495) (lf 3691241495)) (lf 66524279136297) (lf 8120901717) (lf 8255266875)) (node (node (lf 10805829789) (lf 116561118134336) (lf 10805829789) (lf 10805829789)) (lf 103916399665309) (lf 14967070927) (lf 3277083)) (node (lf 128104984289445) (lf 869298094524989600) (lf 8121032805) (lf 3342687))) (node (node (node (lf 1695919) (lf 1187975) (lf 1695919) (lf 1695919)) (lf 12148170899) (lf 16040714439) (lf 139654017663182)) (node (node (lf 102815008792731) (lf 15301640216) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184567) (lf 104576584825608357357961242) (lf 140204310388959)) (node (node (lf 8338730055520019054755) (lf 128657491050586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808193998979228) (lf 122060556337312) (lf 3277107)) (node (lf 129204227498147) (lf 55531042086981) (lf 7584161833) (lf 3441003)))) (node (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (lf 12685025453) (lf 58829979639883) (lf 1071986469458493610)) (node (node (lf 12013723795) (lf 15704580202) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 14295916691) (lf 1859795)) (node (node (lf 10805813397) (lf 105565196386356) (lf 10805813397) (lf 10805813397)) (lf 105015911276715) (lf 51133398294557) (lf 3187075)) (node (lf 8412490009117514285188) (lf 140200686117039) (lf 59930430971941) (lf 3350935))) (node (node (node (lf 237585) (lf 11274616837) (lf 237585) (lf 237585)) (lf 16040468655) (lf 1053962173398221003) (lf 68727060930637)) (node (node (lf 117110136348821) (lf 12215001142) (lf 117110136348821) (lf 117110136348821)) (lf 9076626847213796245654) (lf 990910679573217476) (lf 136905708339384)) (node (node (lf 14966595743) (lf 136351656640566) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 16980353237) (lf 3326221)) (node (lf 819750800901554310) (lf 35738356260897) (lf 1062977070778040484) (lf 3490133))) (node (node (node (lf 385041) (lf 15704342533) (lf 385041) (lf 385041)) (lf 3691421747) (lf 15906611405) (lf 1957999)) (node (node (lf 819742003734659206) (lf 16644186232) (lf 819742003734659206) (lf 819742003734659206)) (lf 66524816023605) (lf 8120901657) (lf 14020088513050138345532)) (node (node (lf 2885984291) (lf 12885819456) (lf 2885984291) (lf 2885984291)) (lf 106115557138605) (lf 17114587295) (lf 3178789)) (node (lf 8560081976655523119240) (lf 13356277955) (lf 925801) (lf 3424613))) (node (node (node (lf 401425) (lf 11275395112) (lf 401425) (lf 401425)) (lf 12550824099) (lf 7583965263) (lf 7584211053)) (node (node (lf 120409073885339) (lf 16912449560) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 121510733439179) (lf 140204243271902)) (node (node (lf 29140078370853) (lf 139652607492186) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956091) (lf 827491) (lf 3473717)) (node (lf 129205167055019) (lf 125908377182403) (lf 15638233256) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p2466241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x239a570c489016a12ba56fc3f50b45271e52b85a28e3f1c7c4e34add8e6e1f0c2644adb95aa22fa56bcad710292b662f488da95af296c2574ad5873a0f52569c39711852b4605a828a959f0fd42d18a5509592b3635283e5157a13fc3714acb83d207b427b84f501da03cc210841d13850dc61f0844f08110dbe1b8805506dd2b2624d851094bf0d9c52f4ac785ea0aea561cac3158b150c32786e2958729d455f4ac182b615142ba4abf8dc61b942a28a5e957b280c21d4abb8dfe1c0c1d08a0c8cb7117c02d85450cb52ae622d8402951f2a3c2fb85eb121d2ade2f385df12252a3e5478982956b2a8c327865113aa016c554c3670dcd2a8e37186e506ca2752550c2e1007603a2547c5f11225275629d89d4951b0e743814a8386c60a5a4fdc9fb0d651eb63fe87ac94d7293c407483f8446016a412c1c310751f1e37386e5052e049c4d9479d8e6e209437a477b90221f1a3b4c9d909911d4e41387c28e63094c0e541c7943a1f6a0e1c0c9038e219c067884703860b941758843109e2ab43984747948a216a398ca8d10dd0a3e3a387fb0f39070e0e380cf0386211c355886f151a219a127c47d0aed070e0678847038e219c26e80c91506213c546886f03861acc2ee886283870e745358843003e007400d880f1026205439687310e661dec3b48753051a0a3c074825d0662053c15e82c305ea068441f81c3049e0f4a546c70f10c52a0e0e388670e36218a51dc3690dc9282e2c285dd0b91214e0c981b88e9309cc1a682948e5701943958748838f033c42381c7058a1374354876b09d2214c35f85d3150a1ee439687ab15411dae35486c08ea30cf418645a98fce209c3d441c789ba032406788470ea216a442781c710860bdc3548a871096098400f801d051a1dec39687ab151d071e0678847019213743a885a9109e0bdc35486bf0ba6006c00f8a6b14462a8c1ce81a10e6e21bc3f38aa9107e071c3b587330f5e2a822d4c01f003a13a44298a8310862a143de87bf0e621ccc3f08781051e0a34198834706660974349886b109620d4010801f0032282c37286e7023a189422f805b0b52194442d4751908e1aa43a88a3b029e1aa453888430042007c00e801b0d821af417c85d3107e2a340e587650ed61cb4399877b0f721ebc1478417068e11f4435857b0a3214fc25a8852951b094c4314a3b9476213a3a8c01b003a03a43a887310f5a211c3548021151a1af2559c2f30d852ac61a986e68edb0d8c37347358e6a1db23b3c8110ecd2916010801f14892abe1c88328955b1aac1ce8a6a95571cbc3dd4aa98d7e174c2fd886310b61994553c57f0b912a962bf85cc95471ea43548a8e9543008400d8412950f0e445434a9f8fba1d9254ec24700f12a6e17e86c09533207c3bd47dd903e1f7254bc9bd0ec52a563ec8752952719ac2e84a9184f20d4c1944a8f8042006c35f8a8d8ba6104a545c6390baa285a544c35906512a1e13c82bc950b008400e8a7e941720d400c8a0a95071aa4010801d00360bcc36086bf09d2174c429848909621ee439687ab08252a06200805a94ff12242584a7d8d5209c417982bc94f71dfc0e38a798e621da253bc6970ef2209c3ff4a758ca2016a539c81f103929c617986c094df0e5c4d74a6d8e5a1fa2535c27105de0af2534c3590dc9299e2f186b294c7126c5314a658a8a016a531c52b0a211e0e39a878294c30c0435f4a5f86ca016a52ec4b114b71ccc3df4a598b4e295e2588a558fc21ff43de4a538f7e29463ec8780949f207c3dc4a4d93d61dfa525c2fb03320772524c8271049291e50e880c948b15fc2d34a438f5a1ff44094a0b8dce0cb4372854508be282a51fc6a9147d290627486bc947f0bdc35f47918e6e1e4251ec01f003a0a3251dc2f70d8128e639987ae946f19143724a35899211ac2e44a338dea1f1c518c811105528be17e86be945b161434b4a2b8922153c2644a2985de2892513c9fb0ef528961b183d6944709c435482f3057d28861b186e4943f098419e8288943b209c3f34a1b88b6016a50cc3f50b4d285e2bf85a4942b1b542458696940711445014a138b8216fc22e8402941b11dc5064a118402188a507c5810c4e18323f9c8270fe5283612580789417086c02d4a098fce209c3b14a078a1a281634d87029407114c3714a018d460c6c28849ff83e20caa4fec5930d4927ee40f880e93f3035c06a89ac93ef0aa42e589f58f1627ce3fe87ec93e311d437f49ef815212ba4f6c1070a2127ae39887e093d3033c15549e78d1a0fd426a84ac93cb06ac15449e3816a278626584af13b327643e149df86521a7438049dd8e5a1dec14549db8e5a1ee425749d98e6e1eda4ebc5c30b7a17ec0ce49c1800606144e049d58a72016a4e9c35d136527461ae835b00b5273e30e8623044e114c02d49cd93661b924e5c24702ed1d0e35387028e771d0c391c0470e461cea4e4c6610b95271e38e8002938b165421c86209387000c4e0c0470e3a205c39c49bf902e1c724dec8270f0926ee2f485a493731a9c37f49b78d4e1c024dac7370fce17224d9c64d0c96016a4d8c4370ac214324d7c273069a0ca24d6c1ad035e26ae00180650e4220643a149a98e860192397c72f1041269e3ff8827101926961f183e10c35268e16f893293430b34169891e933f267c4c285d51325267e2eb85dd1305) (ReplayFast.packedGroup 6 0x2d9e2c2866b16811e3e3d0878e961b004c04e8b0c96cb028c0844b638cc217225aec2710d492ce62bf863915bd2cce2978048966313242e48b2b93e61f22593c359076128c651888028093012403d8afd811202142bc4af78b1e1a92544c5b10d4929462ef85c893f701a403589fa945309dc35247bf8f7e294414549fb8b1e19ea3f3c70f11b517e64fd87b88093134c467807b0a32124451488df09d2232c02488d307ea12b43db88270fce17e4473855115b917e635386ff0cbe17e45534a258c4e2bf23c2c0cf05a22ca41c28b370555012651488df009a0124274854b1166232c467849109a601a403385190f0a239c3688551166222ec51288c715ee22fc1dc80cf05a22ca41c287c50f96207c3ec87cf0f1a13dc15580eb04ba09945444af7944a22cc03480670a321aa417982710d7e2ccc0548b2b05320d642d886a5076e2c9c53e47859452237c459804d009213a42a588cb09a601ec28c86a70e060de43c28733117e289445d82cb15ed2896043808505fa28923c2c04d009228a446f84e90a9601ec353870306f21bfc45988cb09a601a40358519118e1e1446183a7117e0b4457b88bb06b21b94322867a9607004400a84a495ef033c05a825f16260aac566c9bd0f6d1e16463807b0d4e1c0c269806900ce146418383b1159a2c4c3db87b90f7e209c40f87d90f0a1d3c3b2878115ee22ec16e833315ff09841454af7918e0bcc35f85d30bf6236c45b82e704a600ec58181ca959b01ec35386ff00d2012c03580a9016a22ec1798271052e0a6435f86e1032616c456682030c4219ea514caf714512bf62c085a4854f0a9c2e74aed858a2bb459c88ba8e8b1d140324af78a7e2bfa514c6af09d526fe17582d905ca231c45f8a29117521ce2ee88da906b2784359475d8026041c586473789222ca2399c087010a0e74396c2f707a90f6e1d3870080f72d74471807b15fa237a06fc58511ad01ee5b180df0d4e01ec0b2c4e90d8101ee5b186a716ba238c06f84e901be153428c852b119e01ec45f82f702a901ee03d815595ee231a03dc6cb058a0ef41808a9b116e22ec45980cf04be1244439883500f6137401d84cb0f861f143e587370e5a1ccc3a687cf10021e3407280e709ea1a5c15682ab015602c409783db02ca055400189bf0eb92d8e06f806b00ce14ac2b24afb8afe2bea5b0c27306512d7e1c888c296bb14fc06f4b5b810e021456a4b598cc22d5e2c285c896ab097c1444b5384f20c9a5a8c3310c4a1b92573c37915cd2d3e59686a4969b060c50b4b4b8c2e0cba5a4c67d0c352d1e31285a2968b28743db4b43816a0a325a0c1ab0b952cfe0d586970b9629b65368800967b20443c447eb90221faa59dca5b09592b5e27280b515ae1aca59cc087010a0b141698a25118d28a6043808514512a2654488c2966f1f2c59ac7d90f192cb600880130b312ba63e2881f10012b7624483f50992276425645f98baa236a06fc567165a037c46f85f9118d278656e880c8bf31c6c46d40df91962cb446f84d701be153428c8087010a013402488b3166e2cd42ac8adb0a961acc2fc88bb016a278458980cf0f7e22fc399839d0f020f4c198835315d20a2a2fcc087010a0d8c1eb82fb0bf12cd6035806711ce15942978b34966f135c2448087010a203440787370e5a1f0c3dc8b29162622fc05a88bb05de2ab41eb88e706c62cd638488e295b7021c04282c505b22b6a596c8cb165a22cc36084d90912153428c8087010a01ac03480670d3a1aa435388bf11ce1594594852f0f86238c39b87b7162602d459588bb0e1a231c1ea834d07752cb6465854d0a322cb44594b33891213543b44b2d965a22ec24484d9166302d43b4c76916252cb6162848914e20bfc17e88bf116622dc46380cf09b2132c3e187cb0e6e1ccc3b1878d165a1af435388e703560e141574b2d8076174c46d81ab13c7094c0e440df919614642a680df1176032424488b309b2278a06fc06710ee037c59688df14e20372596c0c90912019c43b84d709961f0c39b87b7101a12b406e84d7166209dc4598b3307ea234c14c8199116e0bb45964b33858a0bc435985f98bf222da598c06710ee036206fc0c900ce21dc054809501be29c446f84d713c129c63548a7093c312244f04b2f8ea62032596c5f90d652cae05480b5052e22ea594c0cf09952c9e033887701420362592c7b7019e1cdc3e184ca963b2c741454b238a3215da590c5590aed2c7e24484ac963b1d4c3bc4b1b8946042258cc65f0dfd2c5e17c82be962b0bfc35f4b13891212ba4d3c697134e1aca588c52f0dcd2c3e2b28576961b10f428b4b058cbe1722555caab0dbd2c0e46388b711862c0c054806910ee012441c82e7160a032406788bf144613a4061801103712c0e0bc829904e222fc1678b0311652c2e13282aa8e5f1b7c39787de961312442644b0789261c7a582c4d300760392581c25d04e222fc580c0cf06f60aaa57fc8e315fb1c5446d4afb83561732318c5810c620fdc2d14af98f0a209c3a64af78e32236a57ac873106a01ec05680b313852bce2c086270bd2168a578c1530162038a390c8190e411cee39d806495df097c1554aed810e021416f82cd15b6231a575c6b3136b26d44064a7f816a29fa574c26111852b9e32f87008e731ce40234ae58a9a15da571c5d70d652b4e36786d715a6)) (q (ReplayFast.packedGroup 6 0xaa00cc0190f3d00f6011803c80f320cc03c400f801e01e2006c00d00f1002e0058078802f228c00b48199126005a40bc88f002d20464438016901722ac00b4809914e005a403c8af002d201644f80169007220c00b47ff90f6005a3fec89b002d1fee43f80168fb3222c00b47d3912e005a3e7c877002d1f2e43a801680df01bc00b406d80da005a01bc037002d00ce0198016805700ac00b479f905e005a038c071002d00d601a8016808f1e7c02340038f3e000a393c7fb0e4d1c9640587248ec3202c3b0477190321dc23b7c8170edd1d6e408875a8f4b207c5bf47a1903e1f3a3c9c81f0f251d6641387588f331e843cc47558f421d5239fc7d90e7d04de3ec813681271f6404947a38fb21f4a3bbc7d90f950f763fe83dc84271ff4109469790121a5a3bac8070d2d1d6e40186968eb31ffc34b474b900a1a5a1eec7a307b91cfe3d283dc84df1ddc13742138eea084a09bc75b026d1cf63ac813681271d2c04940478e7e011a394c73d008d000e39480028e4f1c9c00147258e4a000a508c59714212b2e36b8aca942b160450a428f8cca0a3a5a7c57f038d2b3e2ec8ace93f300bc4fc49ad806226b259cc0a3169d2c362518b0c95af177c59c4abb85ca2b5a3aec4a30eb900e601c8aba8e3b007c38e4af185ba2bc2505c66114152a4e2c28a9294c317ec5304b4d8bb62d320c3c01f030d062600f818887f300841fc4481810212025d2c2fd0e912dbe17d8ba4957300a455c4a8d8d562a32206c0390819103e01c840e880f00a4203448581121212060c0250181031601280c481870094061425b810e096a0aec08502b900f6019803c941b00e450640d9806a036206ec03501b9036e01a80da837b00dc0de44038052100a063c025018d06ee01b81ba837f00dc0df41b9806e06e2204c029081110160148404881700a4205419f804e067a0cec027033928c62278b6e86e300a41b846c38bf61b0a38ec57f0b0e162400181890e3a205c3af4a2d89be2ca23e3c05906ed1f0e3e18391126a0e5c4b98379119621544b6870f0e1625bc4b8830106a62ec43e386e717a62994490852f0c9a199412f896712d612442a88a2d14621bd25ebc4370a192f5621b862097a71b1c368897112ce0d4c5884bd189d615c23e3c353174a1f1c37286e70e922e4c22f819500b51f1e13987c68f1320443c489e89003207c4008a2c979f08841eb4bbf886e11ea5ddc2cb13d11f0e3e185df12d91fe63fe87f88efb20443be4b9d8aa2259a3fac81f0fe92e5e08b83d08fdb051419447c3977e25bc5cb87c28e8307e419340658e8201923e1cb9d126a2efc4b7897309b61fb416287c311e51fb65df896f119621545e789710e2a25b23e1c6b3019e2eec409880d0ffa209c3f687c317312f3e1a983cf04b22eca5e6c21b040908de11b823505512f2e089828a978f15445844bc18d22168a5dfc96d10aa232c1808bbf12e22f045e3830117931a9c35f4bc790aa232c1808bbf12e22e7449a85fb12d225b45e0857f0d4e1c04381865f0b921fb43fe87c90ab2259c4798bc589222e425e1c25f019e0b2c1568b37099d2f063858972977f0d4c37286e7079e0f44110845f0246016a5dec57f12d11c8639080029777197c382854d09be033c359880d104e1f0c2674bb983fe0c9a5dbc331176b02a41454bb394ca1b9a3d3c8190f4d2ec61a986e4975f05cc0b88326975b033c4794bab842e0c9a5d4c1ad0b12172a147c6670cd20194147838e974f08041934ba583321d225cecb9d0d521aac4b78b9712e52e8e0ac810502992e665cc85c8973b2e744b64b9f8bf61afa5cec2f5173e25bc35f88cb11260bd45438279057606d45ce897303a60f3c1a98ba18e1625c25cfc2f504f20aec0da8a871126232c5cb8973173b1c043818479029201e25cdc49112cd2e6634884cc972f1c3c4b64655865e0c9c08d89ce8ca7194c02c8654969f02945a74b9584ca0e2c1864b9380ae015432b43b5893614d43738ac907671434113811b1406016a160c3b500e60eca15cc2c10d3a0ae25c8c0cf09ba13325c7c24504092e362a4854700b529962a18a649717015c02c836c97131a9c35e4b8785320a5409280c29427284c5c2c0290b812b3e2bf8ace964f0d8c5934b83859e09941bd82a89703207c2458b7f90021a5a4fbc1ab13ed2a7601b8a9c96fb009401484c296f70ebc3814b7984c2097c4984a1587ea28542d189eb10092dc60c18b7116992dde288851307ca10f25bac11b0a292dce2ec8a6d8d2e29b42e44741902e1d025b8ca4d05112dbe1f0843c838f17240e385a295d31a5c57484c896db009401484c496b709841444aed858a2bb45ad88be95eb03242664853874e0b0a40ecb2b09911ee6024852f009214ac3dc47e18baa168a3dcc8e300f602240428519119612242bc84d311661f8446988db0bbe214c5b685c90d16161c2c487b9103e1f14266870b16de239a3dcc087010a1ee440e84ad095e1c641f880b515ea231c45d864105fa0f5c19886de96df033c45f87330e32231a5b6c65f0cca26e44734853891201a443b87e90fda207c3fe87b90f9212bc26680a9016a032406788bb117e1aa4511827105e61afc14c85fb10a51f861fa85d9095a1ef43fe87e11672236a5b5c4ff0d492da641387c309991eee40887ba966b09e435247df90221f7a3d7cb350f5d) (ReplayFast.packedGroup 6 0x250c067825f050a0b144ce8cf70ef233d44de8973055a0aac261889703560de46338919060233e44b2837b12a933e634e8329065e08641bb4cf78d52250c12f86b70d320b14146828b02f20d1c2e0896513120c040c1891899eb13642448cf396d21de2678c4c3097e319c5c68cef865208641974ced815202d426189728267097c2ea857f169a209c0d587db068e28744de85cb055a0aa4099828e99d72d841968243179933a60cc85be944b16046538a2499cf0aac119838300c93396349828890ef126c659852b18ce144443b8514997314fc37186e7044e32e402d84590ae215ec1e68ce3827e057265cc121024a32e2670c3a7064d337e1fa848b19bb329c2d14cdb8332192432382950532049402d49c182fa270266cc2f30575335e19e851d14a70a2c52984ae84670aac11982ac99ab124c2664cd38156098c1454a818982130c0948a80939316144e44cd1801a003c01a4ccf89d2070a666c57f10b9332e29f85430a5e012442a8a5f12ad3326262896a998f122c27b4cc589ae30da661c15f041a07ba660c5e9121d32fe3aa87cc997b12c465dca5b0ee92b4616e8ad0997314fc263857b0aea11bc22a8484996f12244854cb5844e0db2659c49b0a561302658c5ed144932be2a286e6995b15d42bd846f090928960c18a249957294c2584ca9992a19143dc86e29933302c2a28c98994f27ac3a54a758c9e29d261ecc3d03062342652cc9512ee218455a4ca3823e15ea650c3f10821325664a8c9d8b1e191401380290b852bf664e8afc993f009401488550a7e131a64ec085011201ec2bd4c9b8802121264ccc0b139a0d945324c97805e133264aca3706ce2b0a649c6270b4532460ac83d2991f02d42584c8d8b921a442644c6984f631a2645c3e11913113c2024c8798f21042642c0a90989320e24d853509813206227851498ff100c2e14c7d85c22b4263dc493099131e63a987a898ef12443d24c7589121322635cc6b0a1931ce2e188330c4131c6251827d0d4931be4c68581130931b62cb86a498d7051428a4c69836e0aea633c119012e0302632c11909892f2e1308bca98c719143744bcb86762f2a630c6450b85317e4f985ce982b099460a4c5d9176002c007800d100504be099812f01cd316e2bf85db0b4d316600687fa98af0034404476b8cd626320e1c2f70ed5006e00e801b0386039262ac17b1385314e1ff84be976b2ed4260448f891e02bc2574c5193e61d2a5bac5350dc61b9c24d8b750765313e2c08926989b02cc0744c4b8cca24a2624c6e70dca19444ea4c4782e2080a622c58b13662a8a621c96506f6250a620c7590fb6169261fc9eb0b4930f603e807f039530ee256857d07d2170a554c3f50b5512d61fa84b48b1714ec554448d891a162c3ad4c398b2e07dc30e4c378912132a61ac4890eb530ce130833b186302dc1454c2f801e002c01b4c2d8b1e19242e144178076105a614c1830b552dd61b38a5f1406117428a8c2909890ece37386e3076614421dac5350dce1b8c113849b16da0ed45ba86450c9e016c08d81250a2a1314615c47314612dd629a86e70dc6089c24d8b6d076a2dd4092805b14061454614c09717c12dd6113849b0a6a2db4262845d080a016c1f08b74935716244d54c2781ca1d543f84c2589321c92611c58b1843125c3d241a5835206944d54c1f8b8216f4112819c983b191460e8b8d0dc53076328858f0dca088c10c85c30c3a18841ff84751579306e3ca87d115960c2a60cc58f0c8a16fc37186e504462e3260bc585166130561c582aa866b12741ff83e684a316144c0421390d2237c55f898c8303060419a825103d2084a609c0c90579304607989c2981f0dec4b24abf981615242a389b3157d233e467800f001600343e9463384c21e92109c6330425303636986d912fd302e37186e706ce26ca604c4230e4a1ec2603c57f0f4921d61998874980b1b4c3688948980709941544c0183e6187a5ffc2010ca92ff605f8361052d2fee06784ce97f32fe448282ed11d92fe616c82d711d12fde34d84bd07c214525fac14502152fce20085c297e30914124817697df01dc239862310b2080a5f6c6cd0d9225325f5c6cb0d9225da5f4c37f071624ca5f3cbdd132218bc4c44be59322265c5f1c6610c152f860a2810897bb26445ee898897bf15fc31785a297bb16042d148a39146262c3178982970b009c5c24bdb9312246457d894297b301cc33e4bd3804e009414c4b7f8b2e09d43524b718d9a1b1c4aa4add893a16543524a9182920362457cb37055922ae2f685f51309229e453890505a223a2453c2e7059e23b2451c6290c72260244fc005000e0a0a44dc8f5019e24da44bc4c3024e12fa449c6cb0d9a2522447c25b0442085430e488b87c20fec43f488780ae0422441c027004a0a7243fc61b10b21972419c16d106521ee0c18a1e90ef126c21c843109fa101425f487584c20b6c0c1828890db10e41f348598c36086c3114833842e0672417c9a50b1e100421d861a904f176c5b8481f89aa2b7200bc865002d206642a8818902f214440b481190922042405c86d101520264348808900f21c4403480590c22012401c84510051ffe41e87fe8ffb21743fe47fb90821fea3ecc84d0fb11f4e42c87d28f9f0e445484079907201e23e5c8390f9d1e7e41b87ca8067008c019402b9062))) (q (q (ReplayFast.packedGroup 6 0x2c745944d0789b21e12681c005000e31e437382911a0a0a0c0048d0314021f4a682c29100a2013c13c82f706d9340e1628007000a002463c86e70522200c12e83310d462db442a8d0510ba340c3fd86e30c4a209a681c48904ba0024003800505f20c0442482830ffe214418984d910e215443c24c798a7e21540028009000e14bc3e98c791a0a217416284890a321a7412e84d507ea12b43db89bd0ea6341c35e85670ffe340c2a888710e060de415989e91091341e29f8855000a0024003852f0fa631e4682885d0a32341c2a6881e9a0f31e42e985190a7e21540028009000e14bc3e98d0510ba1a7424484d507ea12b43db8a1d0afe207c2e485510cbe1bfc4384d05858a2154244869d04ba1a840148009000e014c002802718fe17042fd86450ba61fec00b886109aa16143308b310a9a1544438870306f20acc4fb884898f314fc42a8489000a0024003852f0fa6146434e825d0d42014c01386c109a6159c3ff8c7910ba31fc37086451106218440186d50b0a32ec5704c798d3a09740048007000a0fd440f855110e21c0c1898c79109a3064428827110060b7419983dc9a07134c2644c8f902209c442243138d3a1c0c63c88511372092c1bc865f04ba1a8402880290012001c0298005004e09cc13c83ab0626200c42480790dca0b1c33988610cae16142e085fb0ba627dc3fd4c79872e0e7444f8c79191d340634e8cfd872e1c0a67dc5cd019a069267bc639002d33d6385801699e3123c0c2817d016e33b61fb83ef1385323e17e8882990711cc28a4c798012001c002889f052230643ff4c5b800e00141b1835305053066424889f11060d8c42882d1109a0dec34e86c104ba13a442a8489019e0aac3c68bdd8eee2e425dbc15d0ad604f43814bb58c92191c02d4a1b8356161c15680d50e49279e266883f965617322d4c5a908290f060d580cf0bce00ec5c887c90f9a29e43aa878f0392039c1e082ae8d73137401d8b9118f21052234c36906d6016a212c6e50dc60da41b58a1a816302c448043678dca1b8c2df8129107d02c605883670d52250c35b86b90d3a0b142128965019e0fa412f846913ce25cc24484d9016a0f742588af18f6e1f044de875505560efc07149e7931215fc1f488e710e21ebc4bf849113ce255444b86e50dce18945c689970c9a17544c88bdd0daa329a44bc35b06ba225a4f3c37b181a0aac4e8c78f0d2d225e5c6805b08ba1b8a3d7c3b50a6a1b9c371835b06ba117402d4469819e0fa412f88e710e211a44b98c19080226442c284dd0f5e12444bf83b513a231223d7c8e710e213343e28a990f4a1b544bf8c49176e320a234c0cf04be239c438848909b202d41ee84b106620ccc3db86e50dce25544de8a75023a0aac1bc832881630d9c35486b70d721a6c34c899d0162262423486250b7e10943d748238912136405a8a4f09611ebe480817907d2250c12f8285058a239c438896506060d1c0c7819707ba0a244b9877908020ffc3a9805b100e2e4405d8491098214dc4bf473f891213646474469933a0d9c1f486a912861ae434d82c5084a11a44b2459f88fa15342b84469868e097c1428901019e13741ee897308d21f142668bfb092215344bf8cb30a56319c5644469868e29cc54c873f176910961b383e90d52250c12f82c50602240448c80cf09ba06ac2f3803b055a1ebc20943dd8912136405a87bf096102c64ce836707d21aa44a1825f0d721a6c162857f112e0c044b28901068e279c058828b0efe27ac1ee85d90b450f764ce82c50d520d9c1f48897060225944a18901019e097c1a3869b0d72279c058828b0ef21e0454a8753030a05f447288ad10de13745c88af1092a1092058c18502fa033c1a3857f04be2394456886f015202d405880ab12e6130462d88230f1a1fbc39f82330556190c2cf83830e521c8c39289a909261724234846b07ba1f242684c5b819e15fc47288ad10de109439f8821196625fc36584910eb51cfe28c86df0d9614ac4bf44258eee15fc3178643008e1ca439c87b30e4a124c268873f08ce339c21287870d961e924f3c99d12ca0d1c2bf83e904be0b14144877f13d617642d348978b3624640c185db18b61f6c50e8bda86cf225c354894304be1adc34c82c519da24640d58cf113ce255467a862506ce1b9c67b8989169a1f6c4de82ad019e240267bc8e710e2194451b8c49171a26444bf8c0d132e25cc2c2848b0f4a17843308c0f8fd2172a1b3c6250356097c473887106620a244138779131226f453a82a906ce303a67ac91919e2250c12f86e50b7a0cc44c482890bb61dfc4f98bda93cf239c43889e70dca1b8c1ad8a6493cf33b448c86a91286097c16288e710e218944f3833106ba209c53a898893cf33b434c869b0d721adc14286a90d3a239c43886e713ce33f44b94ced8d52250c35c869d0d360b141808ced12c9279e28c86250912250c12f828511ce21c448c8cf5131215fc5a687db0fc61d6452d89e699eb170453a8833023a0cb2678c179030633da676c25f050a239c4388901019e33b467d89551a021d3c3c382ab06f233c44b984d919ea038c1df828a9a032404676828511ce21c45278a9905160cc437286e70a3233f44b98cff89b22b8267ec4c3171a319c10d832c99f7097c1bd8333055627764ee878699ef17044c448978d361ae44808ced0d52) (ReplayFast.packedGroup 6 0x16b40ef87fb18b717844414b3f9a2220e40048005000e005c01480270b8a174c59f8009000e001438a8c5b10150f160048005000e21846888839002e01440148053004e0f1437b8c8f005200240038005004e17042e98c5b167f2cfc4344c5b8ba6161465587a5101e332c35942b39092227c12280090cea218400385990566344441c865f18b534461418009000e001436486d71016343c3ec4c5b90ba0024002800718b6005a159c009000a001c00b8283090e1a940048007000a1a9c1598808913f2124028800700f211e423a8673037e081444f8287078b00240038005002e177c430865f050601440298839078a1964687884d0dae161432f8a6c9a1f0e5c682c353064d340e1418025004e0d8c14d4ccb89a6340a655c283058a0b345e98844878b161401480230012001c00280270b8a174c655880b0b861b9434c835306c61c0c426880306f20f141e181db0ff606ac16485cb197f27d46014cab8ba6002400380050d921c5443486a7167f298459f48398012001c002826510720e5c3ec428785060144027802900a60014013828702120e5c38183270d320d4c647c6590b85227e03c867310c2001c0048005002e11d423c865f1092013c42e889f10d21a9c6478703050e0e5c0844c8f8d4e1c0c1cb884d04ca1b5c62dc5d514171614536489f80f219cc0048007000a005c42e805300a2195c15985d5077a002400380050e2a202c37286e306c6332c28c880315761ffa41cc2830012001c002826504be1f6442284e1869a0c9a159c487005200940048007000a122424888190fa6131429a8d0e850f121c0048007000a145c24887d285070144004800700a600141418809002e1c6c387881710e213841438c8f0566282c32b839f074219cc03c428789c221740048007000a0a0c40480171956215438788710e36205c6888cbf04ba0144029827104f22a34401889f109a15742ac855f0afe01e43e98d0509ae19d436c87750eb2218432b8a5b0fb6203431386e31a2a285c14386b289c3002400380050506202400b871b102e344441c8c9509c2218259fc8830ff5282e1598d11000e002400282831012005c38d881718b61b9c38788710d3a1c0c2ae855f0ad201e411f83d28567002400380050506202400b870f10e21c6c40b869d05661c02441c6610b0a2cfa270c009000e00141418809195621542708d11197e09742c28a0b0fd227cc40986b31106204413c884d0dae34143d24a0b8012001c00282831012282c00b4d17847e096a44fc69d113e1c02655ccab1a2134560048007000a146429787d3091612ba223c445088e2c7a08ac11502222c4a689c3190405323e6888c5b0dc9220e14f8d110012001c002828310120b1464782cd102e211462d88828567344444f8c5b0566220a688c009000e001400b82831012343e38a880a9a1b1a741cb8d0b8ab21c0a684c1b507320ae2647c009000e0014141880905be0b4c6474d058d4600a40128009000e001424884890fa6206429a84c49a07135c64f4d018e2e202a65fc009000e001414188090d422e162e98b850bae2172418c9f30b910ace34e8009000e001437f87010a9a0de4159884910621ffa63cc029004a134c2618c7910a932ae01480250d4614fc262489f872e0e7444f4ca783422a9263cc4e5107930663c68b6d8eee1332418c009000e0014141880904ba1a8c0148025019e0b64155878d0eee28b46628763892220643e9852b09891a262af807885230fd450c828d0d2232aa141c28310ba20c44324283800e0014004868910061d8c42a87ff016a1364141880b09120a4412e86a10052009c2e085fb0ff600ec4208c7d067a1f6413c8849019e2e44550ccbf01c9210601d85d3016a1364244877f0ef21e043d6875314b62a5420a84c9095e2a8441bc47d0a9a14640a785769063001400380090d12200c3b188550ffe0a4412e8a01000a0024003828310161a24401833d0fb209e44248347102e0cc431c8291106e20c4385813310e2210468083970602157c2ae83cf04ae01e2500c3f507b91a2641e87630d1221523b1c6a309d22df2344c27110920a4434482fd10a20024003800505fe1fec24484d907811a26002800700120a0c4058273109a1b34138884905221a7412e86bf0d82174c26984e910aa12245b68763140221742fd87fb002e00ec0d586b90d120722500c48914012db61388849019e09cc426869d04ba26f43a982ab16520de41c5854d0e0621c2500c57f06272f743ba4291800a001c004828310161a7412e8051009e0b14189884504e609c4441884d10920dcc3668a9b09d21ffc42a82d5091221045cf885d0522005a189c83d000a001c004828310160b1434e825d05960b741708811102e210413c8ccf173e213442a885d002e1b3424482918afe329c56b42838d3a09743518009000e001463c8b6d0dc61b9c42a86250662122414886bf0d82174c26987ff050620441388803016a0c4c1708841173e21741fa857f138d0c4e05a85d30012001c00283dd05160fd43bf885d13e6191400b8b5910c10a0e373829f050621141398c1885070a7c62d885105a20cc43518b6d10aa09740048007000a0a1458e82830a9a280418987d30aa221c2148cc790dce0cc43518b6d10aa09740048007000a0b1414888031a0a2124681854d107a2c7624484d9016a)) (q (ReplayFast.packedGroup 6 0x326209dc3f707de2702071c7150e36202c3b6881680a3132c57280e2804f001401b803504ba097c13088110fb21aac4294025873a008e17a82b88013033c0714005804600142e28c9f10d1001e01382bc800b00240038005004a2122014ca6b0961009641e8007000a00240128803005221741fa84891a2a02d425887bd13d61edc50e802910ba0fd40048007000a15fc2ec85a30b9219fc00b4023800e0014004880b1a36001400380091016008c143404f85c202d452b4023804600240038005002e093c43482f710aa008c1ce86ab050601440278005057a1a241ba83d10276036268ac4dd107934060a080d894af17c41fa8a57052132760668553186d2f4e5e981b898c308ec1ea4bd38492349a432c49110c921c61cd80d88523060c1488693143121962a884ca8d13008c14183a70e020aec38182490d11218633986fe90ab0a0c5e9485189121332426c50d08f2186a014c009000e0014014884990121716432824f80460a0c0048007000a1c6c387881710e21aac546839d0d12157c380824901d3036416140298046013c0048007000a1aa40128803002e00a464e88610b0a198407482f905ee1ffc3fd88510bc21c4c4388c9f09c602d401d85c5176e122412745c58012001400387ff193e138c00b88610cc2161424485c5108b153459845c580461aa402789b90e06092c33d83af08e205742bc40e98012001c0028029193a009440180230d521afc5cf86c10ba603a43fd424f96c62cc43f487ef0a9a293c51c8d15049e1052074c8610012001c002801709a619842c28009000e001464f87ff016a0b8401d848916c62cc43f487ef0a9a293c54a8a391a2a03a420a814f049d00a60048007000a005c01186a90506202c01487190e1617ec40b887105ee0e7415d82bd037201cc06c405396561332013c247037100960118283004a009c1798298805301440148053004e17142e0858f0cb101e62c78c60804721940048007000a01e440480230e36214241bc3eb138501e60048005000e21344228283004a009c14c87ff05fe1fec03c84d31a5e008c428884909d2215424483c0882f00ec3c3878b0f1a293c3d68a950eee2c7c20b80e7106e30da572c14f15c901e64268845004621444248009000e001403c82650fb234641418025004e2a5e1ac829a80f300240038005152e01e44048849004621441bd87d9109a21141418025004e0a6c1ac8d009a3b1b2440040799092008c428838510e21a9c03c4d199a32202a344c55d0d112a5e6978d1d10d2008c4288009000e001400b871310e21a9c35e85d3109a21141418025004e0a6417f87fb04a61ffc424803b03560aa454b81c89a671224698c4d9165134760118d1c9a5f21344228283058a2f4a696c48b0a3a12ba695c1ff065d34a63b08188909b213441e4d2784821872692c24b077101e6011885110920a0c0278009000e00141bc837b0e061c043ec855d0abe156403c4c5583fe0ea41974c3182fe31521a2c3451861167e406875310261eb4264859f0821348e38c80169a43153437f484d804600240038005109a202468ec8510e362192578c6d50b0a1dd203ccbf500f20914197484d9092097c0118851058e033c68e8c9f1a3e347464f84d9016a2124067825f00462144163884d15e2345268fc48909b202d4679828a9a3b001400380091016008c68dc8511a331c6443247bf816a13643df8ae099571b0435e85fb060521360048007000a0cc41a386e7101512d627184b4804721240048007000a009c0118871109a34644348ba5100632ac40583530dce146464f8b110fa61ffc592c48b09b22b842a88b2495f3039457c82ac981f06ac6074bc383562f0a148c1830be20a4268cc02310e21c3c43245a18eea1a5c3d28a5b0f06203c258828d0b421aca681c53f0dcd332e24d84c4909b008c4268009000e0014404887119531c3c00b484d800a001c0048cab1016008c438884d1091323e2bf8ae8909b2134369838b04ca332c00380050012340c4018c8f0ffe32a4666c7a50f0e27a2654c007000a00242c2880519523332665c489193f00240038005103213a464f4cab80460a1a63cc70910110a1e4388009000e001467a4023850e332c0114b3f85320f0c14d4023800a001c004884900460a1c4db880919561c0434d8b3f18f21acc40687530a9a002400380050ab21f4c2488b29107934463c782ac99970e7c1d0855d00f10a1e01188490012001c00282871006097c3828379107226e437f880919562cfc63c86b3101a26f415580cf1079323e165883c970b1c5400b43c589160f125bec3c90ae920e634d86fe850f0a0c012802705320a6c1e187048047212414180250012001c002802700460e8441c8809050e21142af87030d362cfc6558299053631e417d834d0ff61ffc42681ab019e0994359880d137a0ab259fc699170928962b1850c913f17242e7858713f10a1e4248023050e002400380051072202416683a10abe1c0c34c869b170a31e4359880d0ea62e443ff483987421a9c3b1c55f0e0517b62f68a24878b02d466b42b387421c0a143c487005200940048007000a12243b140239092227c03b82450cea08fc12482b300460024029843d050e121c01480250012001c002848910322df42b384c48047218468888390012001400380170046009c1e28699167e) (q (ReplayFast.packedGroup 6 0x1afa56dc01103262b9253dc2c716a929ae13f86a4839700ec17381ca87cb0f9421d48e780220302471c03b14f62d0a46fc27115ca2b4c008800691b702d4165828a91a734443f848cb8592060c6148a4d16b5231e0b6819e91870d6437448bf81520a7245dc2010c391ee652787dd0f7122de0d982ba91670dec58541338c7204ca445c3970e011ee65e084ac8e67097c1564525873a2b1a275c7790511022612f8bba810b2a6c060408380260302035c57f0b9501a61388cd880cf18f439c404b87fe222a024c0490096232c04188e301120214034806700d62bf426984e911be22cc384871711ce231c56d85e30d6620343a98a6b0aee233c2a68b088093012c465852b0091055629283f10959012e02584a709d62bf2025c8b30106238c04480850f7215dc0258d5511cd012e2a6848909b21a9c4618155117e2ca43e287c9149e27cc2568ae107d20fd445d88d30096174c2fd88db116e06ac35c86830b9d012e02585c10d7e066416282fd116e0f0446341558e660552599c0c914f92bb625086a48faf0b4405a834704be27742d645558e561f5c2aa446b88d613224f6c4a313d926fe0c9829a91af17dc398c03b05ce1cc2439c0c3053520d60bc8a168b5b0e144f440df88721432041c0df11be020c06f88df10e6019c034806b166629ac4678491011202142bb854d15fa134c45989bf1069037e6ac86250112021459985770a9a2bf426984e91196122406f84c90f9227cc46b88d30bb216b246bc64511b6235c2ef8b6281bf15fc469864501bd2b7e2ef85851a752b6633e861c95a70a6404a8ae493f7041c196462f8c5e1692461c06900ce01ac28e8559119d220e2448b30904f0f8c204460f8bd62b7a03dc1070a2901361f1840480972bf4025858f11a6355c471807b11be1ee437188db0baa183c31286990afa013437f854d0b591f9e16488268b5b134c27488cb09120f0a026c8db0f72022404288e70cca13a42bb88cb116615342448d3a809701ec46f87b90afa022404288d711b6198402588cb0aee22cc2a684890bbe34ea025c07b11be1a646ab88e30f721b8c025804d0cae16b452043c387ea13242d181e38fba1f12043c3e310d101ee03d80838fce239a03dcd5711c61a642be806900ce012c035804d11b61c6c4638aed15fa134c03d88d316662b6437386e30eda29ac35983530cae183c62e88cf101a230c3808b5f09221b643ac407b91b61c6c4638d5711c61a64043808300d2019c03589fb0b1e164c37f870111ae21cc03d855915a60e7437386e30eda233c45f81bf078616b462e849104be078c44188b69ab32ccc3714d579aaa239c34c857d01120214034806700d6236c38c8715118e237c39987b915fa13a445f8a6b0aee134c46588b3019e233c2a684890bbe279c28e881f0356234c53088b69aab1c2c46d4b5f84be09845af88be84df1c9c1374d538c8e0ff430d847707cd354617782969a9f0be435f4d4d86b209cc1934d4b8c4e182a644c9a51911001e00382be9a9308043104d4385320a540928d429a8f09cc14a835786aa0d5c02d4d4584ea164c14c82950b7e1704092845d1a87089c02d49cb8b2e184411289cb0ca9350613f8281102134fe34c861c9a7b1a74194832f0252086402d4cfb943a1d4c64684c9099e19c43488493092a33ea646ca1d0ea6323269dc4dd16612b7e3138ade9a73164c2e14d37894612844084c2588be04a402d4497892e309269ac117021534be1ad86e49a4f26cc1b586e69a3722fc006800b001e204268cc5910b26204268acd1312c61c444ce4d138e121c5c4b245ab8042007c2d54cf1817a02fc0854c838936320c5644cdb81422a42668c8b3001a003c00587fe991f097c6474cb98d461a6c15d82bf028e0362654c1250181327e49485df16623266330892698931b643d2442587ea271a002c00508491ebe00287ae912f001444b4469800a11a2622c00519a129d60028a74976b00145da49cd800a273255fc005157d30be0028cda86cf00141b34a81800a2a0260ec00519710ece00283b2981700146244bff800a3112551c00515452ece0028c2e96eb00145ba4b8d800a302a5c3c00518392c860028bfe80df0014037406d800a01b201ac005006901c60028070806f001401b4b13800a2e32532c00514c919560028654956b001455a4ae5800a2e1a32dc0050cb52b0e0028ac294bf001452f49d5800a27524ebc00513ad016e002805a939f00144e749b3800a26ca4e9c00513a529ae04480851641295e094811d065504ce1648132938333c4589486988ba101242ec44f0875215610c8d129093046c084483d880213123e5c53f0dc517d610b820281c700141b1806f01c617d417d825b04421b922fac00501c60d8c03787cb0eda1b94143822108be096c02d8657024e066414e40e386c61b9c002836301c61f2c41e89cd0dca29d422f8657044a0a7429f80c281c700141b187cb107a273440280e3002e0b1417e82fb05de20243fd87ff102217d43728a7519521ff44038581072e1f6413286d7162214fc3e98819091613944d3483d800a1f2c02a8a650ed9038e00b8363079e0f4c17e8809107a048c071483d800a0d8c03780710f96273465488070eda15a4344c67b0e0919fe08f83d28b8b04740854287800a1f2c4d9836b0c9a2eca141c29705360bfc0cf424f800a) (ReplayFast.packedGroup 6 0x51c0a0832e9c5b091c1dc4e2b8c4e160466e4e298912104451c877486eb015c02c837481bf128406f4387870e0e244d44e2783320bec14e4caf8fea1fa2561ccaf158538961728a66835306a433785ca9c1300347044e2388aa116c2bd4d4b8b0a352a710c25707320f5254bc273152d387e24d8c831462145270ec5350936302c371864514ea046c0928c830a2a28c42624e1b8e361c544b28ab51339344e68989610e1a266a70cc07300ea19ea523ca470d65385e0c78a12982303b46084e15806e0b0a709c3ad075e003a708c55d0dfd19e605a89450cf2258a705cc4d1c15383e242857a9c1b1c544cb4e0b829611e41258e098016003c4034c4d88f2052c125800c82a7054c6264e0784b2081a702c39b153a09c41778399188a0afa701c9650e36265a700c7610e5137fe090815c9bfb049c112845f00b5352613882f11a9137ee02d8401097d37e610e825a9bef064c14c4df5875a0aea6f9c19b1a86170a6c3c55b1b0d37c613b8275100d37be2eb82cd0d6537b62448ae89bd7117c6f583d30246016c10d832b064e04e4140852f021537ae22f822100b6295c11c825a99430c041e783d104b2048c02d4447888e32826f4c51d09f1379e1b0835f00b5378e6f185109bcb126c5648de38a1a03fc218805a9bc30d6c3a04ddf9bba23c416988ec9bbb0bac16c893299c715ec67185709bb71b5c36a89489bb332e40d980369baf29d42da8125098d37562a384689ba708641034dd185fa2eca6e7c3630d3a0a54372865b8eda089432d4dcb831a0a523b1c3a10ec507f60fe800c97e706cc30144b989720da41b58bf289731a8c14d8dcb097229d43744dcd865a050c0854dcb8d4602fc14d4dc986a20d3c02d4dc78dd237161ae8dc386b6016a6e0c6e70dc60d7453a4dbf883a1cea5f9c69f00b629d45f94bd980ea2f62275c75909d536f61c882ba93971c04381824508f2002a024c049139530960248c249a7b012469e4d438092350a6a3c0491a8d349e0248d269a8b01246a2424f8092093a002c04900091ebe02487ae912f012444b4469809211a253ac04914e932960248ca4976b01245da49cd8092273255fc049157d32560248c94985f0124617436780920d9a540c049150130760248c1c876701241d94c0b8092302a1dac04907692ffe0248bfe954701245514b7580922dd25c6c04917192e1e0248b8696430124590400d80920032005c0490015003e024800e962701245894a658092299232ac0490ca92ad60248ab48cb7012432d4ac380922b0a01cc0490071297e0248a5e93ab01244ea403d809200f2506c0491419016e024805a939f01244e749b3809226ca4e9c04913a517161968327028617126ddc57f0bae168a29bc0490a6e14cc02d4db989b61332317c5810c5d36de02484690dca36d6112829a98af01240078c569b671c0458e82c299d301240cc8ce90b8211746a14db1943a26f46c686930559115e2ba857908ae12126d7cb5913ea0aaa1abc04906ad36b61138225053936ae02489b30c393166024800f18b136a638a871712bd1fb60a587ec990f321c2664da7809214f42a0805a9b4b1c4c4b14da39b462674365897e9b471b1c368897c9b4326543638996850f0124005800f050d367e310861b048a080a6cec049001a002c00787d89b2f01246c98d9706d229926cdc61b0c3e165c6ccc2430405365e0248d930a8a27326cac94f0db225e26c9c0491a4e1b8a68acd15133136461808d8f125e24a433285df1b22172402483011b1e24bc49487e90fba1b1436085fb0d362494385892d049e249c30789210a7e12fc37186e708ba297a6c8c3010afe24942fd86c49b1f1a9c3604d8d8356179c2e64d8b89ba2f04267cb2b099d362600a84350409361e024843100b614c407c85109b0b0a0413f88029b07004c06c4d81823e05726bfc1170aed35f616c891a9af70ebc1d68c5c9af306ac0d681869aef0e841cf8c5c9aeb0e2c13282b09ae712142b84d718e1624a2563c1b5158d35be386891e9adb0e2c6b5c7a510521bd26b4c223064d359e3358b4e9acb24a4385892e8ddf0fd426a84890afe176436e87c50fd2132437785c88dbb1f7452785a30dba12b26b1c3f51ac317645a74d5f891213545674d5d923a099448d4d5b8a2e143408e81089ab3253c31c894a9aaf24a456b8920988b01240058c449aab15fc3f04c99993224a26a9c6d51a9731445ac4d49836a0aea684c12506ed340617c832f02e206e2670c3ad19b319d43804cd7849619ea028c25f0912033c05a84d9059627a43c3878d149e2a543bb84af0a3201424eec9dd13d13276024800d001e002c4054a8b82f22a2a58ec2491613012458442cf89ba0b3a33cc48b1939109e2ca84268b5b0b442d6467784be2c722f8c0490232016a1e0c67700ee19e2148c5f1052104ee00f813a859f0b3c1e04c9d84c2335a0d2c03103492b7e3308ade884f109c6a943c584c20f1258ec2cb1639012e1f1804a988f16046a54c2989b23272611c6d518452fbe23c8bee9783177c5ac460f8b02183a5cac6d317292eee2cb8d4897671a9c0b24b6385ea34225afc27919c102c635380b0866b164419a4b558482311a043c5b3010d21560ba88548beb05b42fa481780920034005800f102d2c2e04e8d00953b012454e4b09801a2eca57ec2ef073a0aea570c6a905e6))))) (q (q (q (ReplayFast.packedGroup 6 0x38cc34d86a918f23b02719c9a30732082475a879d040e3af475f8ec30aae3824007800b1c653b0e2fd81b905ee16bc2898ea7057e1a8c0514ebd8412390a71fc4d512e508264d1879d0b72081c1cf82091c7e126c2008e1f1d7a1a9c37d850d146211b475680fd00b6180c12c8229078e15da75ec79d0b5e081c75e4e3f9d6a16bc71f8ebd0df63b062868ebf889e0f842014e3f8942128c75685591c7d3af62ac80a293471b8c4d14ebb8452016a4d1c9a31b493abe4c88997091216143308b30907709c456982be8037006c41d49a38f3a16bc10389a30936156475786ab0145268e2ac89a29d7325ac49a88f31d0625b275bcbc112bd3ad603a8a311cd13ace130833306193ac624285769347081c4d18eaf0942128c728806d07613abe288850d028628c474ec0770761268e3ce85af040e0ebc35580a30942128c7568e3e81471a94288850d01463ab23cec20706f20fa42e989a3093639fc74e8e1f020e0c5c3748ead0a1a15347578393072e34542ab8e09001e327440287fd17be1f6c335879c9d5f268c74e82071c3e041c75683170dd2369424d85590a193ab651883e100e13a7637189a31cfe126c74e8e431d5313a47544eab84e20a62754c4c10a1e387a753c09d01b13a96335898e9d3b156474e4ea39272260474188f69d4324a474fc719123d3a764d18e9b8936322c2864e998016005a59ac6a916693a5e01a80069d2b202c67a88069347268c1b88e69080e1284723800e9d0f003c2034e77835627224d1ce8706e2081c1c983a91ca2145418b86eb1ced26864d0893f058e25824d0c9a1134539de1f485d31cee2f9e4c8899717ce1f6c748ca1d17813a1e1038e871d213a4e1388a829d230dc47348e91110e3a347234e9186e2145425084069d1f15842868e8d8942128c0384887801e002c443840898f3155c007800b1c1231e464e4e8b9d161b4c367894c9d17255436b89909d1326244c8899715e6266a743c07306e2081c7288e079c0e1452287c0970a1d3a0638c89569cfb2fb44a986d7131d39be1328e6d8912316a728c4a1094601ba649c987131e324c4ca4e439c863836706899b1c8b1c2c4c94be797ce2672703c4070816004c4434207840e391473f800d1cfa381c1038e451cfe00341d48e1f062e1ba41c98da59c9a36944ce4e4d9c9a39ba703c2071c8a39fc00682430496126c73685930b7218747038a311c3e1434728811b0dd213a47404e85931e265447f8e8312812f0e489893d178623ea740ca9d001a090c2c981770496153413d861d0ab23a147408e0d8e123832742c993131a24fc47e8e83819e362a740c99d0e1e265273fc14b02862b22703c49b0022381c70f4e2d914638b44c34e6d9cda39f62cb8e729cdb01cc72280150022387c08480570809391610380151cda39142c985b91cfa0034082814b0a2628c421884029cfb09fc1238e7b83f605da73cc3a90756003273bce4d1b4b36944ca4e4d8e163932716c98f0c4e265268ace2d1a2939b61038e6c9ceb2dc436989529ce7092c121861c9ce32674737c9650e32265a68acd15133939b600a84070806164c2dc8057089e39467288e698296050c2894e518022003454e81090486145435181769c930ebc1d6800c9c0f143c2604c8392aa27c6385894e8a1f0464084420793e2081c724850f0b72155c24d8bd700ea01dc1dd8593076e333c01e827b0c062fcc17a81771c0e076a287c07513e2392424d80150022101402b844f0212143a103ce49093627c403b8075002215844d8850d190610a423a810900aa046c08b82071ca11d46130875091970cf44654e518936005420285930b7226e43018e511cd139ae5e089269cd31a940bb86ab03aa074c1eb83b09ca31a7437f41bd8d4a05dc35581bc9c9300547248e509ccf16142e54e65891225b2731c58512d539464f885571ca139866f38e5f85de0a5272ec489128d394603a8015002238fe289810900ae100a71ec5610a25143e2ab850e9a2b1b1c367898e9a27344c68a49f184fe01dc4f88e3f1906126c1918e3d0b2616e42fd8e510d49396e17f8dca9cb30bfc14a4d679146265c4c58d671305395e47288ad1232262449781331285305e4cb898b0cd6305a72ac995131e2b7c47f4e53932e264456f89009ca31aa4727c1bd02ed09462bf82509c9b265c386895e9c5b1b1c364899093e327c413f80751c7a164c2dc8e3f19061004191831701fe05dc02d8bf31c5a08a412c86029c7f155c71f4e4b97760f0423d4e3f93e200542018e3f089e2eec1e04e498852100a71ec0151c7a10a42024e3d9c7a126c723c5570a1938f62ab8371002a38f2721c995133a1c3c4cc4dc79962242a4f8c27f00ee00541d385611b8e390c35389f10b2616e42fd86a5037a126c0bb84030646113c28949f18ac2371c72186a71c8a126c4f8850c9c8b00542034dc79c8a10a46e34e458a260c5c3744e4384fe17f42c985b91c86320c2008323062e03fc301817700b6074c1144e438bfa15842dc8593072e0e9c13f80150ba6100c301844f17761434289848706460c5c0bb81d5052a3904721899512c61c6c4cc4e439b5224fc4c6899304be1b246a54e41925a36a44954e3f802a100c2278455081a11ea71ec50d1c77126c2034e3988aa100a71bc2c5059a0afc68d4e35935a0aa2719ccf5193938c622f861a9c5f) (ReplayFast.packedGroup 6 0x2c07e8f0100b53c6e2ac8f130a193236646880c972f046c5cb4f1993e63632760c0a30ab228142ac8ec09e2f1a8c34d81b705853c561328ae88cff049433f4f1394623bdc2b087049c0338040c34f1184ca24fa787c09500693c367828f0b89ae1aca784c2fb053107f608481fd08f2144a783c61b048a1882782c2cd05ca23b267ac00b193a003467a8e0883e707cc03781b102ed29fe4b8892d14fe23fa781c18b02ed30e6039867d18713c0633a81f30c393bfe2ac8e429d4f06d475382c29dfb065414a4efb8e1624f277cc257079d3bde23a8a309deb322c6354ef3867a0c3a778c59703ee188261cc0f9020630e402d4ebb8a1a269428a4c39987201b26aecb791ab93916351869b19b60b0a720c38b126926960a2850e9343137c359482792a60e2c4a046fb9916101422d850c882f002c08442c186f6256a051c3e90ba60de4051845b0582268475d84a107c20f7c1f189a5104e1bec2dc83ff0bf62cd472283c11da6390400783b917622e942ab847b08fa27dc777870b12e2245c4a0892d11fe0b2426a8089019e105a777c913127a399435c88fa9ddb1994335898a93ef27dc4974e41872639041ad8da49dcf0bf414b4ee58aae11ea722c4a11dce1a9c77249f7932e250c4c889190b0a198412f89f68813116c295840893430b0405186fb062a3aec37d83ff0b720b0425089a5104e0f8405183e91342390a720c243047a08a24d0c5310942004c28c85d3074e0e5c7738517062e0c844398e41134236a44b885f9133126961f183e10942188473989a50646145c0a58e449dd70e5c7434ee98e36258a773c3a90ac2003a772c51706421a92771c1f90c413b8669789d4904f052c4134edf925a250404488fe990309cc6404edd9ce607e476cc61d0c423b4621b867c862b27541ad8c0a8583028c37d85af058239cc75d8015062a2fbc0a5800e9c1713f4705861a9d9f14ac55c431589420c52736c6a516fe09dc036436f8d562d7218ac01308720c52160c6fb0b72028c22d83790ba63b3c2a6814b1d760ffc7688e8b1db217ec2ab85310a5e159c007805b048608f411482c106de0e6473642c194e2379c1604edb923224bc63e89009db33b440518ed78a5e390a76ac7110e1e257a769c53100b53b462ac8ecf81463aec00984a107c20c52766c2f311bd17e626a85f89d97049c094829a991301d46444ec985e23aaa763c0cf11dd3b1673589289d7b263c5e089949b5f033c6d74ebb814614ac55c80a29cc309c473045f98bf22c7a73fc4a3018536a66d48e7e9d6b25c44a0892d00a223fa754c71512da23ec7328abb12513a3e1328c5a9d0f395c4cc8e7f93261c644b04e579b52258c38d89949c8b11e40074bd583ee00342cb8bd49b370cf419b891e8df7028c29586fa9947379c14b4c8980ee0eea5ebcb2d0629209e03a81431462145a37dc0a30df3116c205447384ca337218ac2070a2d08262bc83c90d81081e08e81430211028e10380a308e62f5c2d78e73062a209c1ff849b1cfe100437c86fb041201c463c84850cfa18740fc831f00b62bdc35a8ca309811bee37c8e7313da379403881f915b11be624d86f90dfa1bec30e831f0d491be624d8de5159207e4190861d0df22bda18acc6306b60d7418a805b089e1882413c82708e6028c5eb85af1ce6366c75f8c891c1711e433e4d9b97ae16bc23980a3104e1bf437d8c890c3a141418f8af6904f11cc0518ebf104d32061ab829a97af11cc5eb849b1b361ba41ad835d062e320402d4d9b9cae2f5c2398d9b1c8a028c2e98e7f0a9a126c1bc8c8b1912145432f84791c160c8c64e86c70c4215f437a882b0fd6172272bc5591b35391623980a30496322c6444e339cae265a6cdce9b17af11cc051820706e239a403d882717ae322423c8e869913186c30f869f064614525ebc24b134a01ba413c50d0a261a7c191862088e71b8c2398bd7040e39fc05185af1ce610044138c8917ae39fc05184730b5e10042ac8827893639cc56488270212045c2868c01886e3ac25ebc0a308e616bc739820717ae052c5f7800f0f392f5e05184730b5e081c06f879c904f128c5eb800a8f3b3afc3ce840288e71b8c10380a3104e3a6c23982070146209c73f8c0119130eec1db8ccf18f1300610380a3104e156474d44738146092c6448472910f266c7228998904f0dc47348473110e3a342868bef08f2209c02c8d9a910f0dc4443800f0a2a102434f879d80b2367a239c24b1802366a051c6e3040e1e7405185af08e60ffc24d8e1f1346041c19086a50df63a52239c2070f3a16e405184731d6a3afc03d8e331d2a12840078557134538ce03d83971d1e205c0078b3f9a4632724d1c9ed1d5a1432239c077048608f47288a3100f61454037831701fe0ff475d4209801611cc03dc4a300f5028e3718eb50146126c7548ebc8147082473e89a31d6a1e742dc85af040e0de42e98e33077601dc7288a311d7a17ec051869d0a1a14542a6850f167e39b67428ec30e163b12051ce7d06f2028c736854d1536134c75c8e851d5e1c2c7328c1681473ad41dd8e51014539b67618ec50e16254c4c7894112e2245c736892c9d8b262c4a7893d122624a413085850cd627de16489f69d8725544c88973132e246449789431cdb09847364e6f9252247448d8927124239bc4814e338412268c75a82070732)) (q (ReplayFast.packedGroup 6 0xb06160894a8dd306c41f084a10a2a03fc77f86e90bf9281640489df933621364c9871312c1202676a8e028fbf135444146e987fa370c374479d847608a2232c357064d10260f88c38880f1f7c5ef437185a60b5c4844319894231ac4268f07001d06c60518409080e119437181b113da143440487430632268c5188c8b04fe07d403b85b914090c6620480a31b4a3a541a78b44836311940518f330812101c23286e3063230ac635807b0a9a0dc40518e9504fe36941e08557001a07ec1938dc90f3a17fc12b81b08f3b174c2d785fb08022cd45e18e850e161bce71f879c8633028c2328f33014610245d383190de6277a5d5c4e910ed28162d785fb1409281e49d867711f1281659a8e4e8633028c2048ba713be322c0518409174e119420383710b5e21345038ebf0632113c284832f15ee37240fc86b519f2049454049df80f63a52379c50906520a0474a4465880e102405186f313be28146f18465069e3a1a502c6e31dfd277e3758e4313be342c382850d0d3a186419349df968a277c03d8c6b00de28124efcb450a120ca4195828103fe186403689df18f12e9e5dd850908092d1613f8ba686330a0418c8ad980de2b62503c515063a1882202c27f080906c60d8824c8de71bcc3718e4290131434288844f01fe016a379c40701463c6a232c4070812378c1ad86e8880f126c203849b08ca128c34f840901463afc3798f331d591bce37186f2900724644a18965059e2402379c69f08ca126c2dc8c7f08aa103475f85fb0d46121c204837101460fa42e9880310120f047808ee5001a3d0c0fd832f0a0e15c426988c30de6262c385899091873af45a28a7e8de7359468a889f0e1639544b688fb127a1bcc028489f932e24644a1825f18b520262dc86a30d361a7c38189b70ac22fc433d480389461a8c34d8487100600dc01a880b002e201416186c91a6e167e12f8d4a88cb38ec204849b0b3e3afc79a84d309461a8c34d84870d3e0dc405183e90ba61b8c4618809100600dc01a806f00321e7c40580711c6e0b0c3598d37101e204c406825f0f5a27cc3a98d1d082213246dc880508ca186c32f889e918710242dc849b1c723afc79a849b1d7e1024206869b0146180c46185570e06392a2cfc5b90946126c351869b090e0dc420483e90ba63afc79a8a07101220644018037006a01bc03884d51c6e167c3594a0789363afc2048f35080611543018f2711871a8c34f8e7a880b080419743718812028c1398371080a116c25e853706ae2eac64046019d46260a202c3710c0213a465980bd017e028c799849b0812281c4618c8b080a1bec63584550aae3a54139800d03f60c9c1a68ce2940f09cc2d785b908021a9435b8d468c03028c1b8849b08123d1425d8f4904e6322c03d86fb18d6230c3008a071e8e06347848d129e9316e42008c809e8b0dc420488c30146126c7a284c09e8f01bc63c4f458bfa02fc24d827308020d5c02d832716c207e40f881f5020a268c502c55918f10dc655c8a05080e16e420480a306e201ec1398f450d762b927a2c0a308120dc403d84070806015c2dc8ef31186344c503c559140d39ee00681b11cf5281650284069e8700340db8e7a9e6b04142ad8512940b102405185b9140a2e944618f349e8339441024f359e66369273dce7b0019281620480a306e2230c2dc840300ae281403d8d131de709cc1a688729d5b2eec0388e7f8c363c1c33e4a05880611542ac857086e309cc227837106ae16e41938b611902041c2f881f903ea3ab2204ca051cfe13a465981fd0812126c6458eba9d5f3c3c0034e7f880e07f60fe8e1d03fa2ae4371479d9d5e25ca0fec1fd0a5607f4200849b140a17ec2d78f351de639fc3ce84e91e7a130279fc70b1d091e76274849b199e357442684c101521e74564854d1e822f0c3858917125a250479f88fe978724a447d84dd17853d0648c892f1286240479fc1ab00760b2406784dd15f13cf624d8ebb1c3e28c403a850e9e771c644a24ef383fa100450285b91cfe0bf46f3829d052a12ec34e8a9a96933c1c4268b489cff3cd46d241fd940a16e42d78f35014631fc55c81fd1cfd3b0e420833d18f939fe73e845500ae3afc55c85fb0b5e174c5b28da51cfe3bcc352850d0d5215347618e851caa3ce63858e649de70f0473e85fb0ba6121c251840d1dca3c040848ef30a263b0c2a68e559caa3ae479bc70b182f135460b4e7f9d7e2d942dc82fd053239fc75d4f3581463ccc50248cb8c72232a5b2c6a30a2a31ac5b24f338d4e342a798ca4f163d3b3e13e806e970706ac5c14a059d9e1b8c5024f2f819e3052796c955132224644a18f1704ca06ac2c28f1d0e953cae03b81b89e53137447e4f278aae15c2792c4891e4713545744f219612311415c43cb85320f2c14d4f1f813a00d2621cc4312a93c764f985cc9e2f12244b94f018ab6144c09c8576909b10dc4264c3984aa08a23cecc390a1d07f675f84030f3a186c3108f0700ae00440fe80750cf9391e21b8e469de703646bf4a05940a390a6bfc6a30d360b0c5848f17006d289647d8b91127928160518d7f0ac62814512422f845e25bc26c88fc845f135c26f88f283df0c3c186822f03dd3b063668ef2944b35fc2b18075144a144422781391d6135fe2fe85af01463b0424d84010ab22b2478d89b1090a3c046bf81089e03) (q (ReplayFast.packedGroup 6 0x126c7d485371caa332c28684310be13ea60cb8c2c8b631a842d882949eff163c7bf4fa785f63ada7d2c19300d92f8e2c28be29f4710dc42c4f9f84960e846ce800f001a002c68d86cd10321ff413284891f3d3e8608b8b1a9f3f15fc3ac4f718d561c0c1258f709f3b10dc43f4373939e08641b94cf78016003467b87fc9f370bec0c6829c99470bec6514f999cca3dec49e4e31886238c27cbc39f0742327274dce9b1ed13e564a989711282122413287589f27015c22f8b1a9f2325c467f892c9f1f1aac1d687029f1b2e0c4fa8d8c9f170eac703806c9f1314442bb84178272045c20b4f878852016a7c2c4510a2d3e0e62e833d1b39286e3668a1a9f032b2466581430a1d3dfe30e85f50b851f5621b87d48fcf099419e87e69efb1b5c7a94f7b84ca1e927bcc4d712e13dde006800f0ff927fe1d389fe854b173415287589eeb31d44b44f73875a1c027b8c3af19393dbe2ac853102b615da7b6c3a9164201ba7b5c6ab19c13da624d85110a1e131218cc59508720c625b5c5970c3a186c0ba8b6a8e5701543954f678d3a0a5a7b2c3a10ac61c12436c4a110d93d8e1d58e79001e002c40c413b815e04ea404c8090bf92dd65588b749ec314d424d86e70dc60d64234845d08a63aec6654f5f8afe3d7a29dc9b30a76274c3734f5f942e04ec2d14f5d98ce387a7adc1f913f53a9e1208171037d379608380708c671b4c319421f8446087c0ed47d590b23792294c3991d4d011e02387d50a51376625084a31bb13d661668aee9eaf047c090829697432e844b64f5584fe0cb2121c24306513d4e13087589ea310642894f4f84c21efa58dc50d1636144a7a6c78f055d3d2e6e4839307a53d2600880c2965b2cb414086a4916f09ec45b4f47810201f420a4f1b9b923c6a1aac355032a09cc14a443d80e210f245fc179117d3d162ca843910b13d0e2188bba9643165c13f8b209e7f2eec5a284311b91381e1408e069bcb14dc6f24f278016316278dc329064e03fc777486d8b2a21b2777c1f900b53b6631285a4968f174c1f48b470109231e10b88c69daf0fdc32185a29c37045c0ae4df380b237ca404c8091336386c4cb484d817a332a404ce43156a20244264ed580ea156c5bb4ed392222d0449d4e3b8b1e10e471d80df0a2e04745da4eb78332163c61785c29d5f09c42e182990d3216442c98eae9c6f16dc3238d4297a7161c2e441b797a63adc0db8ed8854f136c1538b988e57126c39547b59a6e28a4408472b817e38da222c72b0f6a111275bc17117a5286e19e8261061512062c48a1a888b104c20a844509013aa62da80849d47139c4804e7b869e086c1934aaf84f22aba5e8cc8d17a1395629b8ac89c9f122416749fb850227ea725c4a11c7710e41f3861b08ee39fa71ccbbb040205dc21b861d049219f271bc537098910b625085110a1a03fc216805a9c0f041c4f68cef1919315e0058c569ad312246dc4d4184f235025dcce73177132362968ed2988735a40ce479d991a1aca37cc4d5166113f63358b3087bf10cc00741fd96c20cb41218204836316442c980348147128400781050a2d02160d880a30df20212051c0850a5e0f7c0518f3303f90c563ce81b883fb021422d84fd062a07f425083e107be004c0518517023a042402d80750272369422b86bb07a2087c1ea4be98d6a115a1efc0850a5e0f7a461cbe918850f7e18a81fd07c2128400984fd010a116c0518517023a042402d807500e604e47218689138a086410a83d31d0d0c5627e80a307be1d0c18a45af8d461404677440980de19ea18ac409062a02122cfc215079d10261ef85b90b5e06c427e808508b614641f485d31d7e100c30180130942145c08e805b1dc632047438a8d0f86230c7548993131a24ac49f86c90912167a1efc5b90b5e06c427e808508b60fa470385fb18fe3afc00984a107be2cd428b811d020a016c7718c810a5e102223dcf171005102608e83c10ba634546d28409001e11ec23e8eef11861c2c4c8892f1e2e227a461c97109aa230a703ced7010932060618c809c07242c0d5893497c3065414c4465990209cc10b846493ff1aac38144fd93fe028c799808508b606c420589ff010a116c0d880a30b5e16e42fd8c7f002a13f429785670a62155c2b48ba71b4a016c73f83c117c1370e48c899112ca250c4aa8e771a2727d45c14c2b9b920caa267c4cf16ad2f8612a81c307a606ec10c824c8f3b09043ce49ff810a14bc77f46e986b627fa0d8c52b010b06c425083e10dc60214286425789d215d2042c6e901463ccc12b81b10dd2028c0428ba707c212845f080731c0d2f865d3807707c2128400983fd090a36945f0851497ef0bf414a4be197c22fdc08b86bb0af502165d3807707f6121403984e9010a15ea034c6a900d12e9e2ab855b001d0f8e75b895c84af06c41f084a10a2a03fc635854d07c60c6437480130146174c7998557001e36945d38c7918560c0412b86f307aa0f3c2b583311b222a445b18f3f19f130ae6d28c2b0bfd33e64b6893d0cee23ea63cc273069a0bf461cc32704720f3a615c5b907fa10266e4840900b52e9e00984e907f613045d381f100b52fde5cb8be0810b128400984c1023e143c5fb808502b92f7e4b484e311ed2e9e6e480850d3a0c9a374c1b107c2128428681b107c2128400986e91dfe145463588490dd5) (ReplayFast.packedGroup 6 0x355c492472b9f2223fa126c45f0cb9081e12a824c8213081c64881088b3f25b43df88fa8207145c43f810306e6088411383cf04960eea1b9ce7f0c42322410c859e81730dcc05c8ea914510dce05c85ff06e62f4417f8bb28df71a9c5e7437397a217fc05c87b517a20bfc24d837319161bec042850d07f6197425e8dac86e72f4417f849b0e5610cc4268e950b2e09d45bf818d1cb61ad425f85330a6e379c6a181f31de23b441b9484d909a09dc05e8be10a6d10ce4368433081d2f3e3a186ff1d3a335a56dc2fd1b1d2a267768661132128a62398bd08f6b194c2d8c08508e7126c295836f89d212fa05cc0b917a21a9c2398ea906de1ed479986ff19ae386423884751d3a3f747b782fd1536379c02d8b1b0b62066c2b78bcf0b851ed61b780b917a21a9c23985fb1d52163c79986ff0cea19cc207886d0f6a0ec407c8e6d0b86128c7d247b59e660de435383bd05661ed4006800b18b2334440c84890b5306ac7a6403997a2174c4a78913127a00e40d585cf1a26257a01cc6a700721d0c37f886d07420e7c3398409801a3a621b7c0b917a21a9c23985fb05e609c41b786ff11be2b6c2048a8886df09c4754858f1c6e0dbc75784a30942064c74b447b8b52172205cc0b917a211cc2fd8ea9145225c475e848909aa1fbc6f98777099a032423d8941172223fa23dc2f304e211ea514c0b91cfa2f4423985fb0ba628a47968eed0e162d726f9c6990d361a7435b86b51be632342868c0f8ae211b4226848496bb253c4c58585181d28a635482f304e22d744cb8f171c7e26445148bc096bb1c2c776827105e61aa44c5896d1cca13545ab8a298fde1ddc26680c908f72b6c00340b997a211cc2fd8b5d017225c448b899d1282122407ec1ab104e3d3447f40b997a211cc5ae85fb1d5202e45148649191a037c07e847b1be20bf471b40fd97a22d742fd870b01f9394672e8907126223bc0d58b911656173a3dac9330f6a38ee17e8d6784ea2b6a07ec94f1cca244c49e88fb03560e2c7a640b997a22d742c78ea90d361a7435b8e3b1be638dc2e181931b3e10dc2188d6700b601cc03780b901fa03740534a298b1e170c725819b0326367c21b8d671ca228a40374d678cfa3dfa5aec58f0bf63aa435482f304e22d7471b84a30942170c0db8193006a288a239cbd10ba613b4239886b11c226544c389711ace1a9c7fbc6ff0cbe044a6b3c987132a238443585d309da2f5e4ce8665022712241fa84d5154e2d3c3f4863d0c76044a239c47317ae359c7fb4bd797a21a9c79986ff1c32335c7ee847108ea17fc17f86c117ae3a746f38f6f00b62c6c12c856f07ad2f5e1388dd90d4a2f5c2864d6788e6174c5f3870b17420fd46b34be792e60fd45f3447397a211cc4c18ff71fde3fe638c895a9fef260c7fac70b131111ce5e885d30afe11cc3538f330dfe197c33a867319463e7c7f98e811f0318e47c04ff3929e399447d893d0d9a2e447cc87c49f3f0acc7cf800f001a002c3ed801715ae2062651c3af163a311451144739b4a320c5e885ff0ba6328c5b8857f1fe618e438589731e2e250c1fa84729fe7265c377896c99470bfc35482711bb22dfc35285951d2a3fc47308ca3032a02e402d4ff180ae0164218852d1b0e2c6a7cbc6a70e861bfc3398f96981f244c49e8f99181d3fbe35387430dfe0e7c1d086731eef002c7bb4d9d8ce636727f6c17901523aaa7f5c2e107b93b0e1308ec29fd3210463e4f4d9722033c16a8f4d0f993f9e38689569fcb09941894fe38eee1dd27f0c4d509ba23ca45fc3f514b209743ac87db0f6e286445f84b094b30fd414b8295015205e452c403782d600da089ca4f022539067208946822712b408984b09fbf25ac33589729fbb01d402b852d08522c6a7c0c3f5169d2f467c08bd10a5e17f47e4c6450dc5332e3398fc297a33e045e88ccb0bf93ea610e822307a52f462fe8ea91d0e3e0440486031f922f446858fd11f852f467d48bd09f933e044048673086e3f2441c850c9fb709942bf848914d93f6626b896c9fa30e7c1d08f97170b0034005800f17090ece24d853507653e067c08fb910113ebe32785390dc5044e08980469f033ebc73e88091d0e3e045468fd51fa23f5e4a7871512a53f564c58715131d3f462e985851fa21c547bc8fd392823e567ca880d0d660b6447f4fd1927a3e644b684d7101e3f3e3598fcd85b223ea7b2ce191ec93ebe4cc898d12a239f44048da913262a3449f8fcd1f0320242fe8ea91f023ebc70c87049f9b09942e9896f0912352a156c0cf05aa0ab27e5c2611a953f262c78fa319193f1e5278cfe9ea31b5c13086970e961e643fc8eb317c603ac7a8413b816e04ea7e2c795061938c634f84ff1c6221fa7e1c39f0742315a7e0c6510322170a7d5ce6513163eac4944fbf92be24f45c189129f7b253c5ac894c9d9306647644fb98a5e3edc70c8fbb0d36128c588870310923ee466b4fbb8a5e0eca7dcc4750a25102625184a11d1a102274ec0751d3910ce03a80130866042428b46118c221b8a7dbc52f10720eca7dac57f12493ece4af833312513ec623b847507ce01c27d7c52b1ed13e062958f8081f32ed4308853101f13eb664685109b0f32346c3850c97a3323434d850d086212145e840f981f2144a665cea91996180a7d5c5851ef92c3604e8b0d1cab145c22885109997)))) (q (q (ReplayFast.packedGroup 6 0x3afc0ed4c0b819e0b2c68f4bd597a20b444754b7387d60692294c19314250dce75f82b79e0e076e2fa862081fb03f44c38971007213b424481db056e04262ec8108856f261c2bf86a70dfe3e5c5178a8d0cbe39f46ae8b7283b7369407e898712e2238443584ed0d4e1bfc32f85d9022626520b9c0390d7903f601c817301fa28fc4c185df12d212244a586cd127209940ed8d4b1fde260207ec0fd0a52251a07ec173007228fc0b985d90afe1b3401c8ff30e1618e45ea86a71e661bfc1cf865f1f3e11d42388f6f01fa14645178b7706e60ada43dc87b122505ce0fb818b02e614a66ac8c830d4e1bfc32f8d6282e714a42ec8da500722b8435484ed02e514a60c5857f0d9a3fcc38585d517aa1a9c2944b0184ca0b445804c019cca1c2c78b4be98d4e36925f3cb891b492f8638c88fa809f13640274bd7819e06ac4f34bd59e2e24047f2894297a30b1c16588f095cb09944e88b828b5b09943d287870b5900de13884a3094232e401b8ae48187025c08c80c2979f097434a89ef052d0d861b081271ecd2efe13084890f7e23e436b8a6c96ef24846af892496d7244c4a7892912be3ecc16d82610b3d1cbe4928627124d00e601c872f0a5e2c447d786e30c8a29d45aec11b02422ddc289846d0aed2c6e6058faf08d11cbe01c872f0a5e2c44371822713aa2e2c1b68657141b046c0908c010a252756588852f0b16297c50184591e022c6a426ccbb09591cbe01c82b58a5e2c44371846908a611647808f9281fb39a458d40b995460bf42c583630eda275404cc2251b5a026414a40a79d5211ca04cc099018500e65e880a71d5211cc5e880a701fa1a9c2fd8ea90172174c79983790dfe197c15a803912a6245c4968941059206ac65f85ce80732f4405380fd01723aa42fd82b51aba3ccc35386ff0cbe0de42e980391cfa2d745068e6f0e5e0cf4728472f9452174c426843391e624d46d7896a80732f4435386ff0cbe17ec75485d30ce600e4207886d1ca217ec79986a70dfe19cc219858f1aba092c1bc833d0e5e0ec407c85c31066188421884851d022dac482805111d12dae19e87191fd223c2514c2c905c223b2397c6a705660034005872f19a110ce6bb8ea0856b1a9c54682b512a626544b88917125a15b44b182611cfa0ccc42642b5951a1a9c37f865f056a10cc73e8e9f1e76174c740833d04c22134506ccb714162442426c5d309123fa46a588f888671a9c37f8f33075e28341258673086621b46bd8e491f06002c66882610e5f20647f487fa8adb1bfc3398f7088671a9c3a186ff19c20ebc6ce40fd97a2029c754847317a2029c2fd80b90ba615b44a9899512e2245c4ce892d04c239d42448da51a96263c0db80fd128106de49685fb122e3aa435482f711fe06dc7f48649176a0cc4219456d817215b405342b5856a24a22b6cbd10bf6359415a870b12aa25cc48c8ec3120110ce0ad83d107ae0e6412d42b5929e25b44898ec311f506de2c785c31c9606dc41986210c3a10dc33e839918d23b3c15d41b393ea0222053c0a717a2126c29584731dea3a6a053c0a717a21a9c2e984ed036621ac4708995130e3fdc4b841b3856a02e46ae80a717a2174c0d9898312d2252c49c89250d9a0cf42448d4b13023fbc4ad82c711ee033c68f41b3814e2f4435380b90ba610cc0d98e810a532c647c041b38d4e2c640d94433814e2f4435380b90ba61bfc32f81b30c7210cc27fcd63128d10ce2e980b9014e2f4435386ff0cbe06cc31c874307420e7c15a8f9f08ea11c47b78b1b0a32357c15b4373867a1cbc56b42b78d9a2484553833d0fd229cc36f42b5814e2f4435380b90ba613b454681739e6605cc37f41f79ff2260a0b9c65f02e60ebc1d681f7130625a44a589250d9a09842448d4b130219cc7098e4900161ff20fbc65f031606cc32f8f80836715fc4a78e6512521b34553826118a1062e740896c814f07dc2e984ed014e0ad415b40a78bfe062c05381b319190ad6716816f1dda087e10f82478e16260a10fcd631741029e2ff818b1fe2102c05341f78172174c27682b71aba174c0ed899712da07ce377898283b72dc47fa857f0e1618e44b98f1707ea33720c5c0df17a207dc6d282f90d5237647f885111c8e12147c480730a51029e2e984ed0a32029c716816f02ea1c2c15b417592da357c4c1416f97ce2622084c86b11c226545eb89868207070c6d240a797a217fc6d283010bfe0ad464680b917a2369412c853102ea10cc05386990b2e1b042b7803d07ae0f5410f8247037d03764ca86651339031e4c186651311029e2988bd1191a09640b7869d020610dc2818be902b233d406e80c7014e3a540c581f2820714c42968c8d0a2e040c1b98227021105be64682590d4a1b042b7803d07ae0f54113821f1ce605bc0df4175991a1a7c35184a3094238c427f8e9503163bc40f98221044e19f464483cf1b4905ce43588e1132a261c089897082df05d40b78b6b02e6188423a81db047e19f215ac2b51b490ade43588e1132a261c5eb897083ef09ec13e8e9483671a7c35184a309423a540d981f71e050ad65e885ff05f21aa428c80b90ba6323429882590d8215b42b7803d1bb2031c71083d507ae10cc1bc839b044e087c2068cf517aa068415a82b7177e3a5435280a70cbe15f407585cb0fd21f7452787930e562dc464187510f6b) (ReplayFast.packedGroup 6 0x1bfa51ac199067207960f281e1047606fa457c9431232240451a81ab05aa033c4574cd9875a3522652c8f7127231665948b3716012ffe15c82bb13bf09f406c463384ca3f8c59444cf83322b4a077c4ed01de06dc4b78951099e18cc2bf8585130a329477f46338ab2266c2a684890c65133e0db80ef0ab2277a0dbc0ef0ab2133c0db89550afe16144a5894d14a227c64f8895294a314bc7e441b78ab2155c2ad854d14a23364349868b050a16145d08bff048e31644c780dd19221dec41586f5104e06dc51f4c59867a1c2c64887c51532304c4898c7d11f5304e53086a919f1091e2bf8247130d2ffe1428cd9174216142bf8693133a38244c48991067a32443e28a9917fe2ed40ad89011db619dc62c894297ff1a4c2be82851e0e3afc2de85fb1db529462ac87890a5e1b8c2bf858514a2304c2bf8bfe982719144c5871312b92ffe4ad8b658e26260a528c9890c8a26423c4c5591b49133e07785590a9a133c3c447998c4a358a3c4c955128e32443e489f3129e1994528458b8e26253a267c0ef0ab2155c2ad854d04c2362429786e30dce089c3cc8ab517fe162c7458a7f16ca3c94745897313aa25b44b48fdf12d617543c484d31d72133c35482f70732304a3c4c1c3126a390437a88f310560b2c3c447998a5e1b8c3738227066209841428b8b06da04846cd84850af6134c6ce86d30f3235ea6cec2611bd936166c286bc9b37255c4b98d8f8e2625b26c4c26101de15642a68ba11b12267424486d31e4536262ac854d1b122e865d089728c6718cc3e28c909b13122413086cd1e45361605886c49af72594568890099e7256c56888f699b32ad45ff825096730e7c66c48498a2a2ce44244aa399fe240251ac9011652250a4eac00b001e003440c48878cc225aa3ccc7790ea63242117c49315d103be27680f912a209846bd80ef0afe16144c28ca513320cf47218a8d127e25bc24488fd045e236c0678cf2856300f40f240ef9af603e40778985156a03e46bd896f1332390c4a8826109121b343ac8779067a2a3449f88db11f903be6bd80f912a20ac407744ab8ff21d2a158c9d5154503be2cd826112de122445288dd10ce2664366833d0eb21a5c3a587a50fb6206c3c7879913e61f144c98887133e18e476b863d0b461b7c5468527095624fc3918f5f146a0e1c06a82b1035e1d4407789a89af703e46bd852f1b0a15fc2c289851f9226326c2cd7b0a5e03e44b0896f1b0a261437189930c8a1c4c7dc899a9b0b254419982610912264c6c28713131a266c61286750ce6315c47e8ad10ef226f4580893f0d562dea6c2c9930a5e254430286271f723d441bf899a9af703e47434d7786fa3aca6bac0b7095d18f631e8185142d270626b89c08b5b1b4c2d642a78bc60a9a37dc25f0df51b863708bb0809309fc0244d658bb22a9a65bc5e11ced2e1e2458cb6958b38745c34ac395862b1452f4d578556035c06a8e34822717ac0894c1b8daa306a6a9c4d51c51270601089c09a8b16146a9444789aa111a471c2e111c534d63558db2983b13a460e4c39872630e20fec27303f9342e6858e4299eb003c67a4d078912341a370c6e11bd5348e02c8db69a2706ac6d840498402012235cc5e70d7133ae1398cea99ef003c67b4ca38496328a670cfd11cad31e61c98c7888cb01642324cbf897a3cf265dc6e11bad06a62c281a89973139c7124cb78d9637a2143c00d050d324626a8c74991319d47b64c6984c23b023a8c6cd0ea1316617a8e208a4b1aac29248c3860e230a5eac3bd17a931462c98fc0984b15647db4c0b85de3a4a5dfc2751bed2dae03b8d8896bb09cc6c24a0d827234d242ec3e110b919be1138c248adb199c4d442b58cde06bc73340f981f215b45ff852f056a2c443718b8b141a26ca1b9c58f0c8a16f41b985be9647370c2f08918960f255c4798b01126929fe22986568adb03e429782b516221b8c11389d517162d741b642b385163df43bc40fd93ea173a07cc0fd007203e415982fd145e1a6434d869d0ada379c296850d1d7e114c2de456d852a0a5c0cd80c31f5910ce4a3897311e624d4720890b1c06033c6ba8f4d0f161a4478c433b892a2c1a19cc1931a890ace07c8039147e03e407e84ed1aba0acc4a9886b11c225c4496894111fe122426c82cb019e10cc4ce8827182a1bec3c383390676293c67f8a7f0892011a219c56d13290ace1598c831aca27746ae833d08660cf44a18c0b120127764b9859f8e1625b2219c70b127a277447d42b3807235743538f3305661bfc35f8a6106f20e7c1e482c5156e10cc3398d77001a002c7c1800f19a2346c37d88188867197c72886cd06f2357466b8e6f08e22c8c19e859f08661efc47c8585177d27761c586fb816a0b2c4ee456d8d4e3e5c5308e7d131e316c48b40f981fa2dac37d896312e2254c4968261066603e447f8ad10efe27cc6d286a90ada3af207cc0fd01f2369237dc0fd0df62dae6d2803915c203e237dcda501fa00e43538f330dfe1afc12580f9075e0be455b86fb128a257c4ab891f102e1b3424482610ce6352c4ae46fb81fa00e435386bf01f20be479982c50df61c644a746fb875e1bfc37d858f0ce631c47098e491a451bee6cd8cd708e211d40c58be103b614645b58f4f1d3d076e2bb8e1b0a2503e601c86a71e661bfc12586fb0762163c07c85bd0b7e)) (q (ReplayFast.packedGroup 6 0x78e78b84d5132e262426481e315ad06ee6d281b1006a15340b78eed01b609442ad85570dce1b8c1ae8dc508a6116403d8ce31522134c0dd8ab71106363c4ab41bb84f21aa417c8b17153a0af20d8c53b1b49036e06d8da482df265c2ef86f281b73524373404985fa3d9a01ac03509da31845d08109009205bc7768e2d043d00d60248aed18c200d406d852d191a06ec15886a9040e0de40d842b1860217ec12c81970561081e6e4869d0d32328473d8327042a20cc1e786b70b7d036e34d86990a22143407f8ebf01b61ad460740db9c4a16f4229805a806b01245768c6114c200d429680db06f20e440d881bb85fa359c1ab41b1956e037c4fb8f390805036e01a8c8d0a6214b45768a6118c2012470385af10fe06c406f8c01080500d65768a61156e012463089ed006a0e541c8839301b6121c1038e3b0805036e4f68a6b0a1a0f7c74a403593da2bb45308ab700920f046308d15006a036c535850d037610642be85911a3220144058017100e1fec330862916ce1036657860a81b727b406d8ba3156e121c3518207081a030c20182fd177d100e68a80df0806102e4c8889f125d100e77d8eed156e100c76288eb17ba1fba201c25f0e16282c4c540df928224b412f80de840f12842438d37100a20643fd87ff0b0a13545eb41bb93da29ac35285110a1a268c0dd8273020a03fc192840300b610f410383de8807016422989d681bf34544ce8995131e3a942c28428806b27b413c82f7036200d46cd8a87094201b40b88e2e80932bb463084030816037c34c869b0d3a14440828048881713b45d081090a3214b46468dc91eb6140c1ca839319ea142c34f85970815142e5d08edd1f3a189432f81750e16142a281cc8d1eb62d142d7840a81bf13b463084031742042457689ed01be3a5413f85970a062c6c56c8379072a0e4c67a84371d5a144c5088625062e197c238850b0aee0f240618a51052e01446b1892495b327b406f8e950402165c13f84ed1742042479f86550c4a197c10f850a91b7097c46d4a518e1623ea281c39105ee28fc45b85fe88072bb42c784270a06037c2018b35086e12142bb857114a2056c35a8e2500b529462818b35086e109c5288a6115b2121c3518f1b06f20e541c98d1b1e4e16a46684b3581be27b42c78ead1b62144a281c4270b1e14c46468bb503f23b74771850318552bb66308da4809327b42868e471bc6102c00680491772088c71c487f8336320232ccc8d1bc5102e74a85950872037c296840b10fe21b47d8840e8a17358c4c4442992e212242ef8a6c881b144c677832f1d7e07ec0b6800d1a7210a432c40358942103435189ed15da03fc2858035166a3b94241805b080607d40c88327044e34e259acb0b1afd00d62508e8d00692bb635189ed19de0cbc7a081fb01b22bb20d8ca6b04f22cd42c881b11c29185630a89d6806b00d46bf4ad981be27b42c78e470a22378c5358af7064a192456c4e258b8208942de416f82de17644c441098212261a58dcb1b1285388647f8917059e2502630c52f16223184558835d1b8a116450185771e6a0572447c849125d0eee1dd888e9c3b015c02a865c9c370924311473b90be227446a873a9c27216c44c88d10e75223e33e888f079d382e496894104be24b44a088ff1c0b0b2c5a146e18dc22ac26fbc9870afe37da535c59314d5090e121832c9bef176450c4c6d84fe31b26f9cfbf129d37ae2fd82ff146937a65118a9d14f9376617c8b9e9baf05e47664dc38e5e24a2577c2c715dd36de49c893b0c4e24f21bbc22706ed14ee29d8c609b13163c5a48db10a2929662bf85d914b122be6c488ae9b6732843704c71886e3a3428a442798e2109a6d8c0ff1769109e2c786470862109c7468e7e98e3191c7a14a518b1e1aa41c8827905ee29446388a87057600d45d78f3f06a22ed23b4c4890ed1351e02b80550cb10d5e13983571a8e0a5c0cd80c303f936be03d8806884f163c32384311e0e39fc5a48e0b084e145c0838eac9b5b17ec17f8ce89a83170c04285be90a72c240078c451a3635044294d9d99de08126cdc6a904f20aea6c4c25f128535c62b183ab0e0535267d78dc4962f1aa413c8b169a0300bc01889e698c33b8437140a38756028a62acc610502041c62a40a3820a1014039856301463e2a644c3a90756205a051c4390145318633a81ff1912165421c862298970ea47b14aed8d5209e415e8d01058529462ca8aec848f03e42ad8557118615642a680b914a22c6c1328ba11ade091c7924b1b9df62502528c0b9174235bc78b8989128615fc13287a50f8a34c448048c385fa1aa40e182711c0a0aec2b58c611e4120a601b80f90ab224bc4148ab5109335c4496482981f2156449789211172210c27689251252312c3858112806f00dc4a280f90ab21e262c58954806f294401b8b1b0f1100de52880f90ab215346a487890a5e364c1288e8b1b123bb4414852f0dce11a45018d9301f2156c35482f3006e2122414c48911861bd44148f9911861bd4415875b04ca1c4c4994d899312265c2ea86f29adf1b34369899c8f131e2407c4d4981f215646cd4a51923e03e42ac892f06fe1b4c2a68d6f1b1229446a486f510561fac7624d89923e1c344964d6f81f215644978921124a35bc496852f0dc618946a48d629af71c4c4944d49989624ba665c7031996) (q (ReplayFast.packedGroup 6 0x1a6c34e8829048a05bc1938e871faa0cc41a6834f0b0a04240378bf102f2214438a86c9127a3994494825f059a13aa428c971132a24b470585dd144e3c32414c69b0ab23eea3ffc6991a81158e355856316f51f8674089708fab3b2c43947c7928e24d45d68c19160d1ed63c98eb28a0710dc34c869b1f46188c2818011040519fe334867e8f5f06ac0e4475d931e26542ee8e668e5715f43d246558caa1ce2383c0ff1f0d1b1e10b82048cff06bc0354667805e214232ac71f01aa133230ac2c1127118062ce895c8b5f22ac66089148b3b183c4ad450f8c1e252a206c50f0a2103a64c586d70b0a01cc03b80b9101e20347cc8fab0d5610341d68271163a03a416184a3161903a613880e88ac31aac7b94557928a3df448f45078dce141c371453b96b225b2298c8b9187a22d2289c22f1249142e3378db48a132a9c4c3450380ea10dc6ad44939e0a35f4475444f9c32050c38343b3932a24a419e894e856323b473b88e8845f24e416082b082e724a42f48924817308bc2ac80b902e6126c7f8852b076626c42428e871f12105e1cf86750e0908be20b80b902e6315411784338146315a20bc559076602e40b9849b1d0e14ac53189b10a1a33842188d0b0e0a121434e86750aee3c6c20b440d8d56140a1c4cd65129508be3398437142210ca075c587045d030642986ab1a3502e62ac83b302e6126c295850d083202e44c68999081a264a05cc5590a56113c5468a6301d6126c28683b31eca02e428780c11faa16147eb8d5d0a161c5446c886311f624f449485e305b232e419e880f10262a643c98d1d13e6334c3a884930b9217341c485088a1724b475e88ff13e6204c65c444f8ab20ecc0b98e8681833da42278f131dee28c46f386ff08da3d9c1e485768173126c295850d14c60e5c0838d0d0e0a3c4c23a867b098a02e411f8327069a0302206c5850d921984314840d178112560678b9119aa2e643488695092a199c2e689e9070626b2284c66d135910f6355843c8a0f2e4c65a4505912e1b9a281c3ad0e0d0b6e16d88e8887b09ec4fe44338936158433984370faa145c2ca8de48783126c75d84c082e71a9c21e81730a7610cc79983c10ab21bfa1e0c673078105ce35384e90ab205ca043cc8b0c3e322c04386228a030bfc1aa443d887a1584353849b0dfe11d4295850c894310a434a82ce887b126c29584730ab228c42864439893614d47b086e70f5e32a426244338a5613a42ac8f3316fa2eca060c67f018110b62148691172110a60d582d5019e234c6c64427928a253c38c89528807251c72e89311a6223ba10fc21f12ad076e0ed892480f7280c03d40379e2e00da1efcd9d065d0ac649c808911ed081e494896d1cca260c47d804f122507c6551897283b725a407c8cf282df041c0b789ec8323015c3e3416f9f0a1d7207cc92504be24e201bc973125e2464480804f131100d601a855901f2318401b86a70dfe197c79983ab19fa05bc1d583a91cf2312c0078f770016327400b86391ac505be339847508e238b40ed81b102de146438c8174806f064401a855901f23ccc1d583a707521a9c67e86ff007a37ac01b847508e2076c103852d0a623234251887e832300d42ac80f918c23ccc1d586a719fa1bfc158867308ea11c40ed8c8d040e1a8c2508e8d0a022ae40c881f51a7207c419642078a2e041c19082070d490ac61d583a906f231746258c8910a632741588cd087830eac1d48e791912003c0058b3e877737241e8437794a223fa1abc5850c190ac61a386fa84ab24cc389893c848f261c4ca872b0afe29543f0421f926634cc47842078b22164c03841f19a8e0dda0f1c25f14d906ee34e869903fe19520dbcb0b065d06c64ab8d6312b505be4b88d63130d04ae6688f271eee275462e8489009d0426646842c81bf1a6c69e8510816302c449740db92e6250c4978677120102e64f681fb03e210b40374037902e275468d8cd11c9e3c9a01ac6af006a06dc07c80370aae156c41488c301b6091c05c89f112a9036e35781b7006e20a417e80f90ab6155c2a68ab5007a359c6f58ab70866036c742816f09123cda06dc58f01b60eec06f823d1ce60f5c0ad8bb481bf163c1e883cf02b608fc11c8bb50c39036e2c78de706be10c43238d9e806b00d42ab855b01b6037c2b4852d0a5e323467a82551e95037e01a85570ab6036c0d8840f0a9a13b455880df19ea2e8458d839318f204240f186c70912294469887c50fba293c54c87b50e7e097c05a867705960fa43d2828d0662167430081ff10da2d144fd87fc81bf036c55880350aae156c0d8854d0256087c63c839302de037c10381bb06023be210fc55b0aae15345d3800b001a346c66880171d062012103c16f0662081c3858c131251081e0b781bb8e162f0a095c0db084e37240958273174a0bf45b78c79033637e414b805b023e0f5a095c0db006a155c2ad81b10a9a06ec530812b12e63c5c26a88af125d06ee2138dc90b1e156c2ab869b0d3a362478d8ebf0a120e4c196800d03f21852095c0db1562163c01a85570ab606c42a68a61178604ac28284390d4a29ac140870b101504ae2138dc90b1e155c03d8d891cfe03142838bb502b604aa0d8c1c307220bdc2b583d51b3608ec79040db81b614bc6d240db9b4a00d42a681b102de06ec06d86e30c4a3bb475c8d630c01) (ReplayFast.packedGroup 6 0x317441185fb038622ac7934823801e003400587fd0d4e2b6c35e8039119e124462e8c45161217fc180802519a22ecc68d8b9110321f141fa882293570bdc4d1c39d057112862508691059d22be5c8825f1fc51f9e3f38f269157346c3f3ccd10e6706ac164825f019e10b459b873282671f9c099489f9a0614fc11386e2912f14fc260488389ba334243fcc6710e70bf4362486d8e1e03a2429c0d513f2173c2e68669135520a649687151251152e094854a901309c467445798ae215e4403c12302b919b620f866d0c15200e33781290b2a170c22d83e100b6086431047ff893a0ffc262866f0b850d5617d835488cf0c646d7408b919a00e447240018d9600040458b87198e119c21147e1897e1b8c373845d14bd1b262748cb28cb3154463a46559e2e00e42fc463b87ea261a308c937070a25622fcc489173516e64b1851d12ad149647789071cba3d320dac1b50a49158e6778d090651156629f85048a5b1b3c36889768a233bf402d450385ca2402033c63b00cd12564b9848b086700d44bf44198dce1934532441789ba05ba206c6e50dc60d6c532440987ea1f745278aa9080f3fb425843e796aa386a1e5c6a10d460f9a1d9c9931392263212cc0391011091e4c48f1712e602e426a89c6843b1b8c22c857a822311c423c8578811b023408889c2842f02fc02a821d09d2085c14d81931b4e131c26083ff093e201a10bc217048e08742748259017e0154540869f090e36b44014259817e0bcc5598eab052e16e409484c6843b02fc02a821c848f02fc02a82fd17fa08763518df107fe369c26242178d321a746d6821705fa2ff210bc6a912ca24044a1891910061a4425041f5891625fa0eec6e50dc6150c234416f8bbe12520a6c58f176a170c0cd81931b3e114402d40ff9a061b8c0928a7481df045414540df8a5e2dd205cc97307ea262201cc0b9006a00e2051c7e112d900e62ac803901be05bc4148e870146156401c80b902de03fc077892b0d363fc434e86991f86105c0a68c5682df028c2ac803919961bfc381867518ae05bc743410985a223f207fc0a30072315421940a38072156405180df80ee19cc07f85030dfd028e01c80df03ea15640848995082e077405c896d127a03a467084d701461d8c0ac894f0d321a6c34e86cd1b0e3fc40de8fa9029a1ffc49489831bde15fc7cc880e83eb00e40848e8683bb3dac2b180e881bf156401c80b90212037c38d81dd0e2a3a1c6708fd712e2238443588a91ef2250420b87030e0a17742448c9d0d321a6c34e865f02b2361c7f8820b029a24b416686b3101e204c40687dd153227cc3a98c3317a62ea432a81bd1f521ffc4c3863b07ee36ea0dec221044e0f4a0a6c5591b0e056420b80b91bce0f4c12c821d042a08841e581bd138a3c3c061814c83bb3dac2fc40df8212315406f81bf8e2a3272084c55910520424381816f01d21c6c127881682df14bc61286111cd103fe21b86730ab2284474686590a2e3d146f240e9801e102201cc0ff132603fc12383b31332156401c8a8d1b5100e605c80ff12de1224123898d0766266431486c90cc216140748559127e36a40b789511fba00e4077826512561d6c62d8de70fee24541ab82fb03ce1034646819504b208a40ee86531ace06fa0b7c0ff048e0ecc4cc8da9017225bc244898d0c521b243308559072e343438187051c0e1a6434d851102de39ec0f381f5042e0d5c7d887ff0fee0fa44c2899f080d0ece2ac84191f71091e07f80e918ae0ecc29640ff848e03fc402c6db1fa903fe2ac8805151a03fc12386db1cfa02e438a8fd71cca16147cc87c5017225b426b8559151a24f447d8839819e1332206c0750ab2214c37f8839081a3d9a429c47108ea01d42ac8e3d1f4215da428c80f19711c1e47788db123917e62ac8a8d0ac6205a07fc2470db63f5405c824701d2156438a870701fe20141cb8d0d0e061c1470386990d3611d4288896d0a1a39ec1a78519064e07d410b82151f621ffc1e783e9133e0b142fc48059b52091a288c5590a2103fe06f80b913aa0304007800b001a205c24484d7072e34341ef80ff100a317401382cd1a3a203c5334805869a3bcc36383268e0f1c5c12344eb801e002c0068804848f13ac4c782471cfa15642c280b91ef2265474385dd151a3f4a296cf651d0d091e27580e901be32742ac80b91d0e0e5c68687030e0a381c34c869b08ea11c42868f6f0a3214b46468dc91cf60c9c0fa82171f621ffc77983e91c5a091a288cc8d0a1a1c1c28840df8ab20eac0828d7101be1a6c72a44eb81d215647dc8c250cf610662ac88290e0614bc61284751c7a0c5c58843b38ab220a4381852f028639a45018ed481d303a44c689930212266436480b912de156424485851f1e24fc3148e87073e1c0c382869b0d3a091411f824902de00e40778951125609943a58c5b13d6245417d8a4b03ba2a2c4c2416f8b0a15641938dc9069a14b4495850d04be10643ad87f717c504262ac8c251052092c38140e98ab205bc36d871502122fb405c80391f1e01dc4a78fd5127a25b47328e8719c20994074858509ae1c143ac823f04921de41d98fcf133e1794525891287670ecc49488db11f505be084816f0ab23ee44ca416f821215647c780b91f723f5473e89411ef216142ee8f94821315647c7807701720ea438187050d32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97c57849b19b9236ca08ec3291cf6047402d40bb89d221142608c53017601b24d5c25f1c09268e26c8aa1186d233e354827105e6001c0398147037201a241bc48b09c634b42568155016602b441b488784023d52441c587184121c61d0839f001921b61e38dfe90c3137c47d485589b63ca2422cda71bf520e605f88238a8213022d5c5ab10b520664ca897912da365440bcd2d0a3a2aaa408c69d05290e561ca800c9017240416c89428caf025443845119f9a24f2037cb930132195a036c06d00dd01c617d8bfd1bce1442037c07100de0032403c03d03c1200622e84c4852302d427181830592097c5a18a4d05211ff64b7851d12f51fee2a8897c8fcf3f842644215842a096a39bc4df0e6d1f662a783868fab148436f47d3966e21923dac8070ae11e7e14986ea8ee31b4c36c8965007225620f7c7710e4203cc0f7473d892229b237cc6a70d731d8c59c8685801a157443045f18916154437c45bd881a29d42a2835d0dcd13f62a884fc86cf163c32286e30b7a116c1b345cb927a175449c4535849e1294198806b16f217143c08a5b094e00d429a45c595a2236c499453589c60fd405a84b50a3212c4371848b0c4a24dc4bc88db149a3552275c3af0019129637385451399106638988fa877335ec48f42e98dc6187430f85430b2a10ea15bc88712d90a0e4ad8ca5129507f674e870108f21c0a0b7c077077104ce179829681bf12fc260845d0be100ae1ac86e701be00ac071c5350069037e1ac86e50dce117c00b82730022037c4e6805b19d6025c69140df80aa049c141402b86b21b94373845f002e09cc2e2821b1626016c3ea812702da0a0a013c27306b237346a6401784e60d6437286e7146e29d4328811d1d96064c0fe400f9276183c49c400d8032315c005886d1c11002e00b8f270032315c2f288830072233c00586b3101e1244013400b802e3c9c00c8c57188a003c0068b0900160ba401540278032315c007800d0016005c79385e51106311458480e3193a009c40986b30e2e00ae0b78816804f003c006800b0032315c01587fd0afe00e446780e3193a1b2c3d2802718ba005c7938c4513e604cc4088aad01bd04ce2f28afa81c72a643ee800f001a002c01587fd0032315c00b8f2701c631741718027030604ca071c00f001a002c07180de854f1b5440041c58c8a163c63941bf901a26f40d582d7102627cc2f285cb0d260aa43a982a682df0b1416b89a3102100ae00c8c5700562e1464e402b80562b0c40b40e9949e30ec3d24017802e037e40b802b8032315c38d80e8805306647844025997202d401440178056382406f8c5d188a2c240128d1b001a002c00780170072233c00c8c57059a220c2ee86b3101a1d4c248883919a104ae51585dd092213246dc855310a5037e006800b001e005c00c8c5701c606fa060cdb9165e32e2015c01910da315a00cc883001e0034005801700323824389870b0cca205c405824f09d616142ef85c90fde1ddc5e387d301be00d200cc00d0016003c00b8c45161200e435388cf018200ac62e8027003220444d588170e32202c35e84e9157a1afc25282f9025500ae06086a7001a002c0078017162a00cc2f08f26803300643f386a701821afc16286bd001e003400580270072233c00b8a61102e334438c87b510150066007800d0016009c01c88cf09221ff42bf802b0ff607143d287870f8a1fa406086a7001a002c007801711061e7c00c86bf058a0c0440b816f19a1071601c88cf001a002c00786d90d961b543ec880b09d601ae20c840c8057003c006800b0ffa005c2ea802703560b240c1802b101601ac3ee8a9902672d345a8828880d71d943f481c50d0a01aa015c00f001a002c3fe80170f3e00ac67b813281832c2462280c11356346c2e9803318ba00e44678491001a002c00782b7193a208c66884e9172220643e2851d1f8d0ade2e98039119e1244353800d0016003c00b8883056e13ac33d86610b0a211437f42b7849e0306007800d0016174c0198c5d004e00e44678017102e1c644058abd0d720a7c0608cd105ba215415b85ff0e7a1ed627487b4856f19142c78ac50dc60adc6cf8ab91859215601c88cf09221a9c006800b001e005c275867b1a422b7a35cc00d001e002c00b88170e32202c2e9803318ba009c01c88cf09221ae420684191a8a13aa20cc9d308311ae640b8d1b001a003c0058039119e124444187d907621d0c2a68c5919a10a1e3bb84ca80671a9c01c800d0016003c00b8c45050a37a401988170e32202c0ee8287179a19ec38083b1164e2d742e286e6806731146f48d1b0072233c24886a7001a002c0078017110637446688819019e00cc79384cd03561ae43e4868318bd1ed6006800f0016206405a8491002e220c2ef8d4509d60dcc3fe83f50afe0f745a889c686e717ec322840d06e504ae248800d0016003c00b8f27025617dc6a284eb0b1e28dc32286a510aa1882019cc451bd2346c067800d0016003c00b888300662c546f585d30ffa15fc1fa8b91190e1f143e487dd13e6355434085c88e7b334440b8039119e12443538883001e003400586c10d7a0be42e985fb1a361ff4067857f099a1f243e689f30f1e17245738aee82a31b64078815106fa154c06687b50e79024e130849101e6032c0558cd301261e02455c81d0b9d208e3538adb0d7a) (ReplayFast.packedGroup 6 0x383a13fc27f05010a564d78295125126be130825f129e24f4240c39106a62ac409186e4852b12044d7893d04ba302c1b18294935f0974132825f129e24a41a98a83052b1db43728dfd052912064c9825d1c8600e42408b3f127a099412f8fd7125226bc1a683d1064e056450689cb012e3d9a59fce430902097435582bb0e020924508423b8d560aec11d8a1089030e741cb893d04ca253a091c45f07a20f3c091822100b511ae3b6845f0dc908f611e8df8846f1acc16b8813101a06fc4f989bd0ea6344c6c680d70d221a4c240846b046e1d1259ac5750af615742424a0b8922282a597c9950d96368401c897890d3322c02588690c352cb61a6874918f237e41eb4b29939a0d6c4e98b130dc52736373854913992c5e12f818318812c361cb83d095f717fc3ccc0350526194c01c8da509d211cc18080850d8914b657688ed12360b74499443988e614ac7ae4293806a01ec1da413b824a088c149836c81c704ec01c8d151d1601ee07180350dce371403d8438827704ec1aecbeb15f6263a09dc35d0a5a1a9c52a809d12762c344b5802b124e103409d879911f12c3629689b18d4e2b6a1aec52d0d4e2b6c52a852d0daa1a9c1ae89670b7a1a9c04e89370056248c2068b9311ea26c43a187010a9a195c5fa82450cee0cc419549b191ea00ac49186a70f330de41d583a9001a384423880508277189452a802b124e14b404e893b0f32257416388d5113a0d74586868f0d161d0c38084790cbe3864006824513623704373898117260cc46e285d50216117419786a30b922d3c3f487dd1532285c145813b015233224d8c66f14ae042c195479995622ec41cb845f13610d763cc8b0d12ee19841ae479994aa2c5c36a896b0b7a2604594865f0f321032594ca550a5a26e43808b278752195a58bc49f165a2c466e08b130ca234ba1aec6d506ba2b6c4b3435d94aa1b5458685bd12ea189c6b1409d84f20e9c4ff870108f2386433d8d35048a2d7c197835d013a042a296c52d13221b544bf4aef8bf62bba4edc8ff162225c21bbc7b5120224bc1bb89548f6b1c2c22bc97911f624a44a7837789c60f121bac375079a152c707415d822211c43da413d82ba04f422b42e786ee24020a9c1530a3e276c3a742db85ce23c416d88ea85cf0b9c17082dd12110b9e48f82e712052c464968917009e261a0aec4571462057233cc95711e2138c33c4b0d92f21b544c54b0991ea337c47b4afb8daa25f233cc95711e2247c33c895895e319cc33a800c946724a45198924959b2b344f241c5958a001600281c495df164c70b4aed97aa2f4448f4ae7883e36fa56dc4e9183a1b0256cc2610ee920fe41f84c8957b24342a88918957310a44804ab58d2a1a44248890d11ea10a449b4ab3892225fa555ce4112e52aa61288a550f490a0e1418aa3892225d2550c90704c2240a54ec6570e052a5e4988707128d2a46627892495171c040a586fe95030e841e94a6b959e251a533c95504c224ba52acddb129a1b644bb41f583ea25ca526c2ff052d292e2a88974946b24bc475891f1246247448d855118b1222e353888a804f09cc1ac8a97065a025c08c80269467183c4904a3188ae015c0918d72823b117c337811c944f240c17288e894231aac54687631421058e2c487a502c617322f8c3f511e513e666b86fe86230c442f884f894470d8c37549d586d62752509c0330bfd28462ae800c93fb033c16a8b29166e30520e2c1c508b514a600a85930a5127ee00a8a1293f3174c60b49f78bf62c5213bc27504ee01b24f8c6e50dce29d42db8eca93db237c1b4836b14ea053653286e2800b005c3228d93146e0014094814c91bf1b94373865114c9195e2ae865690db1aa41798ae103ba237c2db85fe90771a6434e8dac8f2f17ec01e8a348de7047c35ac3d107ae08f412d445b8b1e191451b86e30252016c111880318fd071632586e31406116c0e246578abe00322f8c7a30f2d0a06140806c8acb2db43ba445390ba11d430e40db947e036a0b7c07502dd0f0e139832c876f09944e88c02848f1a7c30e84750c41075e30e862308a610ea0cac2f5150d02561d18d2a806717ec17f80331b2e13a401a85f909a6014c04a8a650a8a0da404c8a3a80a7260c47b898112722f040678052812b094427480350bf21ad42e9802b09a60254371876d0dce18945c98469176e11642bb854d07863ae204ac2510db6075c04a8943032a24da0ebc97313da3ae204ac6db012a215c46689791512044a04ac251012a065677685f0812b3a2c4aa899704ca2a2439e403389d21ad42fd82ff09a609c4019819515a6074404a41958bf613a40198271006a1ad42e9802b05fe134c36d8a7d057e0de40e88e59053211a405485431b26094474581951dda27b437a882b0ef61fac5538f74832b265c4c489910c4e091a04ac1d704e200d42fc85fb0ba600ac17f86db107601a4511819506f203240a38a65076e03646c98077012a3a2c2b2829710da15dc23e86570de627b62a88eed10ae23344b38979022625d2379c0b9190d195e37984cb1dda28ca0ebc27105fe0d8c605829503ae07441e78657144500ce35a85d305fe01bc2ae855f19b200ca037c1dd0d6a2a3437f8703194619cc2388b93176e15dc337854300dd275e3548dd893ab2e4c37249c391ea23b44e188f8938b25e449e898b1387)) (q (ReplayFast.packedGroup 6 0x13fc4db89b90cae0eb42a686a70b36253c4a68adb0806251c3e287dd0a1d13fe4a7894d0c4e1a9c32f82e995b613fa140c28105d219e633c8a548503254c140803911250ba6174868512aa192c6cb891d0dae254437185430a7e116c4a3894b0a6a23ba36bc24f0a951a16127864d8b162512174c24f128a0ba43c4864b8d5619b2174c9450c9a29944a7864b13661c4c38d895512a21a9c39884a505d207f437e81211d610ba601c889312a6253c6cb891d128a0ba4322894b0d0a19b438d895111de2b6c29a89468d0b253c4a286a70e362542174c4a500721b8c0a6854504320ba46d586991c2119fe09289b281df1a3c05b80ee81eb09dc14d40638a32364a000c48b0d9613dc27a800101ea018c21144b9873a0bd41e741938972064c08540c18922030233cc0391d1519b611e8f6b1539192608586a48c8f15fc41f40d781ae214a095c4db0255027601c809c82a702cc0a9408d8dae3f2a00ec01d01190096272802489fb161427e44678072119a31ec039169102ee08580ba889f051422745f595f609622dcc01515dd16de2c2866c893f175431e40ff8a7e03fa24ec5d50cfd025613c809484fb1274629410b893a09f205ec27b021501b605e806c81f703ec0364101820201b2083c10700d90296052806c813f027c036409b813601b213ec49f00d9025e04b806c821709f403640a1814201b2009c01302150046008810a81b3004406c457b8b7225622a5c9450e36253a2a0c2a7131514a60ae86fe894725b438d895688df19144ca800b13321774251897d092223fc26f8e570776250416c846d819e115e359880d0ea636e21ddce4302af3dac50840db8aa6035c662400b8c8a2ed4251800b01b6055c32389d707761be439882cf0a5a0de474e8679090a3ad438c845703150eee2fc8da50602056c1bb83bb08da27721ddc99d04060de41dd882688db1474236870b125223ec592893c88db24bc4a1890103e21edc3a98b9086ef25e44be870b12fd0dd64b886cb12cd0d2e13f8af6850f382c4b8415781b617ec5da86470c8a15042748be681b719143238bb502ae036c2a08da481b70a1c06d81570016128c3248bb50c8e19143128da5147e070c0ad82f709a61ad41988dc906961c2c49488fb12da02d440c434b925a245c4b888ff12a602d4170884115fd0a1e06d86450946055c0058bb50c92191c1438973123225fc497899d1c9a0bdc0ad89010d6a0b846e48376850f19142748102840717e44be894112e23b7c47f878d019e13642a8828681b7036c29481570c8a128c6d1800b176a191c3128ab70a82080c4968941122e037412f82c901fb06ac07e89e48407080c3858929122623ec49e896d12f228a405a84e304be2b346964203915a21bc472892f12fe24644a181f512e6147412f82c913ca1e1c5278a730f4a1b7c2c4834b106e240206dc3750d0a0de429481570016128c5da864502b6152c55580db0cde11bc09140db8c8a128c00581570d0a14a41ba8379176a056c2a586490c8e163c2db84d30af60cc43b380db0a9a15dc242846d08e2188c2fa89fb0405036e2fc8bc313961c2c06d457b914e0f4a2a5c6490c8e163c6e48b4507a6307c12d8d1704723afc31143758d0a0de429481570016128c3248bb50c8e19141ba8dc902b61ad41e986bb04b608e403b8a571c1d0dd61bc8aab06ea056c35a846f858a11bc4ce837712fd11be3da882686eb152c09088a707aa1aec1ba857b08de15d2453c25b0ecf01dc0398485161d1bce28e8b248d0b14a45da86470a83150427485b782b632b2294c64502ae369221ec9590916255a1d8c6a716721bfc38186730742006219bcb0308790c0e710896282af1a9c00586f90e6208f40ab8303176508f67b583af0d09055e00582cf0e620de437c86a709462ed432386450c4a32ac3b3856b02ae1bfc33a83b08017128c3248bb50c8e1914312823d0dda1a9c00586a304e209cc13a86f30df21cc41bc85290caa0cdc0ab83b10cea1bfc2a685a91fc216da294c54101750cde35381fd0dda19543b38485146216a42a68fe1066e14a441047678dda195435381fd09a612142d48e21066e208459e87191be50cde71088930b6e15342bb85190dbe0cdc21345b79c421c6421388fb18b224f2294c77b09910f9645388f112120b54499400b847a002c167c6a70e620eac1d48684801708f45da8647001616dc71b86bb1d962cd4090811f0535002e50682fd135e163c11e86a70d4a36b42518649176a191c3228625171207f427484850a520f943988d99059e188c28c86750dfa15dc0ab800a8e631a9c3a187010cea195a167c6a705fa07f4352848706f236642d48e210c4619d437e82cf001a05e40ab8ecb0aed0b3e44982ce8b5323c448485a912650b3e5f08731120e0b3c4984731956e0cdc36f88210ece2cf46f98b010e622412506cbc9047926be1798e3715c11e5e26e8c58847b191411e8da48de70bfc3cb423d8c8e379c17e823d0c922ed451785fb0b6e1bcc14e423d8d3a2ed43238645135e350c34e8f57107636946f3823c939726744a98941122e27f447f423d87ae08f41e849af8c8a0bf46d244a38c8a00e40628e42850335bc5b88952818b192464680c50022128c05d8034818b2ed40628035017e1b22062c0c5093600d2062c0350d922ed408f8649191a391c32380c509d2) (ReplayFast.packedGroup 6 0x134c40e83e31d72038c19f83490e32262c4bc88fb1142218c46c893d0b0a0efa19fc81d07c61c6447d8cf9127a359402984a1125227dc489409f89d2134c35380390e62027c38087430cbe38642a686570aba159c12281b71d720cfc139832f064e046c0098011014a1a942be859913ee2adc3ef433f8dda19543a1854d09921f244f987c5149e1ddc75c803903a23b1475e89c31b821cfc1fa805283a31bb432a84c90f8a293c3bb8eb900721b5c4e289c319fe147444d8d8b12ed06de13c81b71a69027e39886ed09d21954269803900121a2404f81d10d76038c320833f1102249c73588431172248438388ea867f098432080e30bbe3514395833f0a3a275c32c464181c6248c13085df0c811cae4b58fcb12411c1e33687e88d77002407186ed0caa00e46ae85df0c820cde19b8d4507b919066a589768ad728a447582d512350cfe4bb896b11f2249c48882e10789074604f868900121cc407186ed09d21954269803903a20cdc64b84c90a9a1c1432f83dd067e10fe3f48bc087bb23e45c8893a867f1fd452785850c523474306826504d607a449b88ed117a211c49a851d106d0cde3e489f317821f244f987c514e6293c44e88d510be25dc4b588f90a3a177c0b18837067e190436f41d1813e1a2439886ed09d21954269806915c20bcc1388a7d01922b4c0e8816b119e06e403b82490e0a153446184cb0f9227cc0cec71907c5027e00487310dda13a432a84d30072027c75e898f12fa1fa43f782a70eee098413284cd125a2ccc4a0409f8d121cc407186ed09d219542698039136e1d0c32f854d0cae15742b3856b047e092437386e30662189404f84c91d721f140ce89ed0eda358c141419d9aba1b5c3d28585140d027e37386e3044e0cc420787430a9a26dc70c865f0012038c376865509a61a9c01c80690e5a141c5c5833713ae10fc55b819d05b6027c35d86d707ba098469a80c919b6132c352872b0f890f76350825d0b820fa41ee88f9141623d21eec3dd15be25aa36bc9270b0a327a04fc6bf05760ae42da83cb013d1a2600484e912da1cc44c585850d12260c2ec89b70e86197c2a687de8d131cc44c5858511b2218c45088fb007225e4274896d01c61bb432a84d30d120a9c3368261132a27b449446898f8a1fa42648b910a9a24f438289d70cbe2adc2e4466d8a3a293c53982a704d620dc19f86370dbd19664c088a31abd193647a80b512cd1736451851d1abd16e65c888e88b1725044768937126a24141e28b15123506a601d87e9035103362488553019a132a11ac5cd046a17222a5c65713fd149624884db134d111612f8a7711b5109e28e8768880709443ad43bf89b214740678b910aca1f141338a4f106d0e2632b870482830e240a0801087133c7c0a0801286df1a6c1b7428f82b22a020f2c2f70d89051e0a380d8825f2dfc0364009825e2514004858b12aa08f42018426835306a42224009825e251449888ef05a2152c4a384e3007a00d44a4848b07123b1c25084cd120e1f143e68deb15321d543c7891d0e0e022405a83bf001104be4a7828f12620ef42a58947006a2524245838911de00f45c8812f0f8a17ec2dc83011bd62a640f2891d02f226aa147c54b128e135401a8949051e196464889550a9a2a32147c5df07121f244f98fbd192a08f44a9870b12a904be47789070076251c26a85df118222240d582d51d8e344c5c885250e9a1f24097828f18bd152e2a58ccf0c9a25544d88426847b1aa411e87308a9719b4483854b128a24c425088ee8a97152c3368907129e178449881ab07120bf447784e9176621cc4aa80a70cca252455a84dd0aa222aa2a5c66d120e152c498466d8cda0c044a283890bf6253c2748b890e262552336c3890bf6164627486c48a6b2024764833908af1644036438988ae14d4336838905f22eca1c4c4570a6a1a9c3368689128a24c447782d100722524763849109ba13343e487cd13e61e3c1c4865f0e020de44f48bb305fe3572344c66d0a6a115c1808bb28d0b27346ea8d928cdb115c27485350cda24c40e184270c960ba2222c4dd09221eac3e284cd14560334222466d8a6a241c35388ef0cda2a6c2a5c54b123919b625089448a971ccc477453592aa320c4a984570c9a2b6c287c53f09d21a6c3f044ff95360bf46e74457806a13fc4a48955128e115c4a544ff806a25244a3894b129e13fc287895311de152c28c86e305d2192c69385351239152e4a383f509162b3c25686250c4e1f04372894d0f060cc4353866d03ba2a5a287c9470916252c6ac851d14d513fe27188ee88af15442bf85d90fbe19944a742e9807225244a68403129e0ba41cf849108ae25443a188ef0a9a2b7a22bc4570a9a100c01c894f158623bc4a48491129617544a686610b02137c598445788062b0c4a58039129212444a785d5151a24c44778ec705b2137c22b42e988062b0c4a5894d129e189c508893109fe19841748951129e1184561803911de137c4a48491129617544a686611096230416c86b3101e204c4068aa913e61d4c13489c917a61cdc2a989ac85d32b0c4a586a705d113fe32b88710d11100e201854b12a1100e01c8949129a253c201894b092213fc37186e714ea04844778adf0a9a26e43a1857708e2335a27fc403129627b448e894f129a146429f894711de33fc74887b68807))) (q (q (ReplayFast.packedGroup 6 0x1c644bc41a5801e1a9c66b8e190a51027e04f819d8d4e003c36082ff0bfe2e220c5c0390bf226c4248897c82a305dc08540d78922333204fc6a7001e1b045c4809f00de1a9c00781510316054c01c819d0a9a035c2fc89b1092225f44bc871912b1035e2bf80090072023c0d2893711da035c26e8ae8834b15fc0d2857f0d4e003c36082c506f600e40d486d90f2e23d20d4cccd15d23f8438c89b111fd06963b88933062623c20cec7051d3a04f20c5c6a702a605446ae41538e022c9c37f41518d4e04567088a8b0ac20032070c1ab11a62d02037c06f001e1a9c5c486c1013f0c042ff406f80de027c1d68657137201bc04f83ad075e003432b800f02b9027e47b806f047a260404f87430a9a2b7c4c140a38d4e0e9c4ff87010abe195c2ae8245036d01be04f898300de24944ad8939058e03e401c897510b6234405182cf13020a9c3c387c50fd2105c47b40a3807225d406b80a303ee261c04f806f01f2256c492885b1132234435380090c2a07f419980e11302141c28c8c1b0a9a13e438140e18e6207dc4c386a703fa003c01c89b1027a2f7c2a6828281af038c36c82cf0501028e04f806f01f2028c167840281471df40fb898700de24944ad8009066601bc4d881da813f00e4551406f8d4e003c36082ff121e29c449c88f7153612844ad40538afe0fd400dca5d15b1003e0298009013e1bb427486550d4e003c1ce823d075a038c32b801b0dfe197c05189d705f21afc03785d30a0e146406b8dc316ed035e128826114d9028e04f800f075a195c353801b0dfe197c1d7800d08c208f4071839d00a6002437684e90caa134c01c886d156e028c16d80d70d2616142c3889d11aa217c4bb88f91222249c4ae803b066605440498feb02a61efc0d284491862238a06bc2db0b9229b43f787f104c209b45508a390eee1cd44758929123e210c45c89230076104c6148b7313c5028e4b38e631242098439e401b813e003c1d683af001a08f41ce805309d2134c00d80090dda19543538039156e028c06b896311fe263c4ca8ebd122e02343f88253125a1cd46eb81ca81af038c06b8a4f150a038438c897911f6228446c866d131503864788959111a2574462866c81af2adc3d587e91e8e0f8c38c80cb956e25e447d88a1131606a4489401b88c21bb432a86a70072275c17c80cb0f8a006c26440cb9c5a094400487dd1552098435f85d301ae032c4b8863b1925035e4b68983081224a2065c7dd0e3218044ab401b8f561f143f48ebd0dda195464b8251099a04d400d8d650bb20adc7a382350b9a155200dc9811782260a007c0530012027c1bc86ed09d2195426986a70072003c06b874f0f0e1eac3e287e90992153408a80cb04ca062c4fb8a6115da3b7c58380e10036224c45888f50a9e14746ab858707d621320c5c6ed0caa16e400482650dda1954353803913ca0b141f282d50d7e0ec447a88fb11fe174c0718336819713242a686a7007224d449b88ed117a211c2a9854f099a032c0c589050bce00ec20983eb034a2c642e7418b838227dc2fd8a610a5a162a08ac053013e13a435386ff158607f40c58cd681af003c02980090dda13a432a80d7126a23b408a893b0df224cc49e87191282062e1b98004822b00e449b86d9110a211c45e82a70cda35744f6894081af003c0298009013e0de437684e90caa1a9c06b826501c61e942c283dd11f21f34067878f0556038416a8a611221035e029800904ca293c007809f06f21bb4274865509a61a9c01c86f90f8e2a1408a8a25192e13345c885df113622c447886d9110628ac06b87f10f1e2e0c6ab88e913ee14b208ac09f001e13a4376865500a61be400483790d4e1f343c780e111f623c45c188e913ee0dcc38c8ede81c32c0404485a900c727dc48f400f80a6002437684e90caa00e4007893911ee09945c887c50f9a2aa43c78b010df2256a007c03909d21bb432a80530012023c26986a70bb215fc08a84c90a9a003c13280630fba1e9452288930db21bfc46689670cbe044a031c053001200e426984e90dda195404785d9022a13242a686a70fd22c646b2400f8afe24d449b88ed07ea1b64266800f0f561fa420884131aca03843408424801f0fd42bf87dd149e1e9456b800f163e35740318940822b15fc27484d30f8a1f243ee87ad13e6045449a83f51aca104434085a2822b1f343c787c500a6002437684e90caa00e413287a515521b6437c88f516022562047cd95127a28942bf82651fc5014e04f86ed09d2195435383a9074e195c37f865f022a014c4c18a2516563592029c2cf022a0944047809f07560ea400686a70cae1bfc32f847101c60e9c1cb86ed09d219542698053031600ac206862517262edc2bb851916ee358c49a85df03c5062e4b88e2d0c76358208ac08f0d4e027c1d486570dfe0eac0068471074e0e5c1bc86ed09d219542de8eb513ee0c0a047c09f07521a9c32b86ff0cbe0b3c07183a7072e1bb4274865509a600e419f819d0fd21fbc51c877714e628943fa8a4f07ba18a468e8be306ae059c5128629192e177c7a384cd104a023c44d84ef0842107436f8725031604541078728833b027c1d583a9001a1a9c32b86ff0cbe11c41d38397059e0de427483e3033a25b447d893d094201446b289131d8a27dc4c1419d813e0e5c167819c869325ac2ef853a867f) (ReplayFast.packedGroup 6 0xb6e36d859b003a1a2c5b88da3006a126c2958e4708e60fa464585a31e6a1f6c0068a1d03fe021c32f8d648287050c00842cf95363692163c06b00390ade30e862108ea10ea158c00f181a368c5948280842f15444ac41f597e219f20cdc327074a0e8c0064059806a368a00ec01d10421fac15b401d9322265c0ed80e3003a25cc274819b1312160410b899d0ca60ac40fa86a91286175402c8919058e2d0443987e90b621f74559862f1d1e05e45d2800880b300744b984e9056207d434d88390d3a066c3cc8ab3058e01c472980590a9a01d20fac2b1042e267400e897309d207d2163c2171ce10ac60cd82170ca600744b984e9125e26744cb89910e3225946c285b112fe174c667894304be26242c081db01c61cf210bc19b003a25cc10b8adb053b14fc287836f0a0a141a10bc01d12e6085c129c53f06de340c0ee845d08d1085e00e897309d229c40cd84ff0056265c36082ff1645066e0cd89ed003a25cc0cd82170d522b6a10bc01d12e613a40cd892f1b0a17ec48c85bd14ce26444cb8943196e1fbc3bb842d1201066e00e897309d2265c071899d033624bc38c8965199e361405385fb1566102a0cdc01d12e613a44ce819b03eb2a6c0d2419b803a25cc10b84e90d361a744228da506be066c5fb401d803a0a740fa899c841f138c12941f592fe26444cb81db01c607d42de89ed14ce16142ef873c83eb26444c489970093189c0ed8d62803b129c47288ad1322265c0ed80e30c52067415886df066200d44bf81f50092174c2c28b570fd2293c3fa8be506ae108420e820f1c7e1cf425781670039012625381f500921edc50e82b793222f044cb40499202136425381f1095e24bc0548049145d0ac6253851d08650a7601c829313390a6663a8f310f890a0e156894284a702d4212423f8f6e1d4c432423d92f2198c4bb42358fba293c20385a684531244165825f199907f60648aac83ef13a454d41db9dda076c007899683b73bb4330800f132107664ca8661131d07465448996838f333c72141b7867a236a0d8c6cf0cc6311a0d2c19d1d0d054614c81510539067636d80a28317153c2a9874482a713745fd413384e204ca0a8c6a10ffe09da07ac0f502232c4c1b4811081eb064c0a88a75017e0dac26285bb07fe03d20a8c15302a205743cf85c282bb164c22b4153832613140a8c40108d21baa088c549162629d40cd8111053604f6350827707fe170a088cb130336152453a84bd0b86314422b40cb933a26244a1892f1196265a052c1250655028e0078da480df14ac01a400f81461a9c00786c100721d8c088865702a20ea4445824500de056c1e6832703960caa037c0a30222195c0a8888b048a08fc32f83a9001e01bc0e186a715362e242fd854d17862b0c37c8e850ec6038c2e9803907a60cc41a78351027a18a40a980cb04ba1b7c19788210022004c3dd87eb014a3b142e782b1108a33fc7014153801e028c088865702a2222c11f8f4b1c460ea41e98351069e01bc56186f903861a9c2a68e85153614640a98fe103a1054e00786a701462a6c03780bb11ce131a088c6f90d4e003c36086ff0e86335c1e4811082a3003c03780a303861a9c54d86f9171217ec2e98657073e1c0432f8d5d01c600e409e8585156a29b209ec91111f224ec39989268197161431486df10422ad43ad40a380de003c05182cf0e6208f4005858f1d3a39cc32b813c81470544037800f171217ec2e980390146257c4ac83e312ba23c4484866109221fbc01d84dd16621ddc23d854d172211f4499857900e638641d7838881470544071806f001e2e242fd86a70d8200e40658913121a24444748bc109221fbc3bb8b91120a0bcc0518aa102b9032e0a8806f001e2e242fd85d30d4e00e406580090146054c2de8ab50cbe0c0c2e487190fde1ddc51240cb82a20674071806f001e2e242fd85d300723e34065818b036206dc0d28a7113da0c0a0d2c00f00de1a9c65588eb15be04542a681a50e8506de0ce80e31f1a00e4007806f1712174c2fd80cb1f9606c6037803912f2265449e89ed02ba098449440cb81961c644948a711279032e13081a90922351468e88d901950676071800f0d4e1b0401c897711f2128449d82f30146249c004826102bb003c5c485d30d4e045432f873c82a301bc0078b890bf61a9c360869302a216140ae891112ba23e44c782f3014626c449380091cc60ccc7f4415d8b0a24ec488895d094223e20a8c585013f262c38c895c811f19a42b6407580b6369c2b88455097d01be0ce806f0e861a9c00786c11712027c2ff8301027a01d40ae406f8d4e003c3608b89013e15342af86570cea092412285ff060206c40ed86a7001e1b045c485ff06020be412880e30ba6027c32f806f0072054475c808f00120fd40db81c682a31a9c00786c1171217fc0ec82510ba6027c32f806f136238b40e383e9097e1a7c351815083b700e424385f9098212fc6c08e23166906c604f86570abe1a9c00786c1171217fc17c81d9060219d40718245047e1bf42a6865f00de14640ed8e2d0ca63a140d88da704520cc436f88210fd635920d8c1750e3206c20edc09f0cea038c122806f00721b6c4d8854514ca062c047800906b61ba419381cb802609fa047ceb904a20c1c6ae808f0e9627ac4f986011d8a0ccc3078a06836f18942068e2c8353)) (q (ReplayFast.packedGroup 6 0x13a406581c704ca25541638501049a197422e836f059d031605d857f09d205fc36086a90189072612f81c78eea1ddc5c8890082ff032c17c80c5920222bc4a140bb9312002c00e40198032262405d80c5003902ee065852b017605fc00e40bb831e065c05d401988e6126c29584e90196166c3cc8c8b1c8e0f046358019062618945dd846683132ca41da417b8bce16141e2416182c205ec706417f8b1e35020b0c17b0db63a1c0bd80ab04c205840e4898d02ae24fc16588fc82c309840bd80ab007205fc055817b131a055c54c8a1f007205ec055897b09221b3413087a502c224fc4c6899310ce22941df87a10f2629cc19e888303121b7c108863f03de304418687d909ed0626055817b007225ec24886cd04c21e942bf89850afa24fc54c833d051602a450f8179060e14643fe818900ee19d459c869b098a217441788fd007a216431183e70b6a1ccc11c81df122906260bd80ab067a1b3401c897b092209843d28a99143e0a2c05487fd1326177c28c888302c224fc43388a5077e1e4c0f8869b11fa21542628cd3019e1ccc1f48721190e1c7423f820d06bd02ae01c83bf0f421e4c54c8a730d9a0cf413080ab031228f450f828b015208b432b83ed151a07c434c869b0e2a22844bc893d110612443d281610afe260c18786730e0a0de40e38a1b0ea2189410687d518210c3e4bc8491114205e4366800d02b2100c36f86250422170c0f7885d0c42079c185830f070e30442a7841b09e9100e28c851d0aee25b464d84c483e307c43b1867300190fb60558804845b02ac36d8fd51ed600e4116871512f2030649e80cf018108b638a88fa83130b3438a898b02ae24f2055c7150156057e17288fa815700e419e8a730e2a25e443183bf0f262a643668261143e0a2c0c486df0a42148c0558729041a0c3c2798d1c815700e44bc88631142098461187930d9a057c3d2858d0e4a02ac47d4189867a1c5443188a1007225e413083bf0d9a18d463b86cd0b1a18dc0c441f18e021bfc1cf8656839300e40bfc17f12f504563558114838f0de41cf8a1b0cae079c69f86fe83131e4c61186090311057e279849702be31a20c4cc11061d05ee007817a82ff124468e417b831205fc0bd86cd04c226245598c06838b06240bf817b14e61b3419e800f131225fc4b9851d0dbe18e44cb418982fe05ec01c898900de1f7401a857f093613a425f8b471b0905fe0bf8189036f13a401a418982fe05ec0078a4f12fe13a44b9851d03e105fe0ce817f02f6062400780ca83130c04361417f82f61a9c06585fb1b0905ee54c8a730d9a0cf436d82610dda06dc274819d199e0fb450f828b02f202a465981c702f61a6434d84c10a321b7c312870b06ee16fc47d84910aa217ec26e81c482f706dc0ce8ccf09d2071c54c833d04c20fb414580a91966287c51e86ed077e1e4c53986cd0db61af453085d303121c2c1bb817f02f623ec450893d1106334c5ca838b035600ec60887251436279429087730f161b7c53c8635039208b466141c787da06740db84e91532071c36083010e1621ec4c141c7836e13a454c833d04c20fb414580a91966067466786ed0f2629cc36686db0d321a6c26084c3163614641c586df1436189445181e7038d0fb60ce81b7199e1bb436d8b1b059629420c4ca99067a09841f6828b143e28f41df879314e61b3448288e910fa24345ca838b0156220c50d820d02be304438f85210ebe1b7c321818887db0a142b58905059623a20dbc03515320cf413083ed0806259c4ba88f5036e31f449b89d71219100e2cf8a4f0a3a1c2c67f88fa87db1b34130857f0bf21e921eec96d15a223ea1dfc3bf075e23721e4c00f11c90f16335847a877f1c5446c43b18d66290c7a343af801e239438588d88753112c22486de874b09c46a843a38106130a058c0cb05fe02c21b4c2711cbd0d7e1c3830a86b70e4c78384311e350d2e2c1826b0eb1041629581050ab62b2219fc0150b2e0ada10fc223024a016a10bc217043d0cde52588f71a6624e216dc5510e1625f2141c8fb12da25e4379893c83cb23ec4af8b011279071e2298620838b244c47d89fd127904ce13f86a482070ffc1a540939232179c04940cb932e00de00e80371312071406584e9020624642fb80939202250c26e80930d221a5421440cb803a00dc4c481c51b4a19544b9890109c6246401d801d006e26240e2899d0bee032c35482f7006a368c4bf851d038e24bc1388d67119e001c6c180c91e1e133409987c50f920cc453987ad0dbe1a1c20a41c78a3a0bdc35482e1078a33fc00487b7150e1d4c57a40cb8caa25cc48084e3123217dc049c943019e06ac5c889e70f9a1a4c3c78282806f007448c8037133a01ac1278d9700122594497818310ea1dfc53c88d7120100de0ce859b012600dc13982fd174a0d347738b2d118e0f0c0ac80c319e20794239403781260c1c0ce86db0b3600dc0e38e328127240426e819d123217dc31c82db0db6166c00e88e510de22b40048337125e00dc5338183067a0b8427481c7143e21dc4a180cb0ef225fc5598b17019e0fb44de87530126160c26582330e4a062a19bc59b123217fc2bf8ae11286099455c430387d2166c00e8699060621a20f2c3e9123217dc31c86db0b3613a42ff8d550fb628745ed81e51ce10c4e1f4859b03fe021c181c65f1ac1) (q (ReplayFast.packedGroup 6 0x21a42808214805b1a9c00c8035005a06242748da5010a03f4180806f0d8903f6489870b122d01be01a802d03121a9c6d2806f0d36391c27484730d3a1a6405385b10d6e21a4645845d0cba19f41e082271871021601a81c1010a029c2ff4085805a00d40c486a703822adc6d284e90d9207c400c86a90d8a21fc43982c514c621dc2a6800b1786041438586651aba209c07e402d80de0a4c35380851b49001601680050315023e0168005011d0c3e002802d15cd019e002806682570014016812a861b00b40028cec8607001470042cf800a355a164c02d0675044e0028112808f001402342c7800a00b47af42b1805a00146084283800a00b467d426f800a00b44e04269800a00b46734003805a000a12cc02d0e4d09560168720849b00140168c1a847f00b43924239805a1c7a11bc02d000a26a2116c02d000a1d12032c005005a019210fc0050e5107d60028722836f001439c40df805a00145654085806a1a6c0db84bf0982387c06f808510fd037e01a869b036e12fc2608cbf1c3e037c1128ba518cd0416037869b1c8e00d4082800d03fe1b2414986a70d3a1a6418c863d1ce62ee41ad861d0862158c10f81f5012d07c635481f112820a4c35380190d5207c44a0893d0cca24dc12a850f049e2b0c2a885cb04a21f7c49a41f18d5207c449e42159b4e0dba0f8c6a70e1600620f7c02d04dd077e5dd8451067d051e15f814705750726002802d09b60dc411b41c791f6244c4bc84dd092215444fe417f9e222542018c3630d6a00c451d417b84720852072c34d1619031635786b30b5e244c0628982806f25e428e896c80630f5c11086b4805f0d64681402d805e00b400788ac805f03942f188a4805b00c40168895092200bc2a884d10f9227cc549889d006e05ec2e8857f038e05fc44c41c78e162282072c02d112a1244018802f01ca22940e484d10f9227cc2e7800f115a05ee33288a081cb00b444a8491006e039444884d71a0216142bf889d113205ec0bfc36711510396450817b115214fc681802d112a124438d888d157e1db41a9889d1102222433c8fca805b00b44528039115a1c3c450402d806e00d427486bd0d5222142c882c50d9202a4018802d005e21e426e8af901ca1a545b4874c806f00c42e9817f114a00dc44c857f154a1fa43f787dd0eee071c44881df112a2d1c23941df82fe229401885d3006e226455287ef0eee00bc24884d1039315440078018806f05fc45288a10bf6174c018802f001e00dc33285cf0fde1ddc0e38891014e2254248855109a1071e26a866682ff05fc3578259112a12442e98031005a325c3e487ad13e6173c4508683082905fe26f887882f71c5445040618502224c36c897c80bf08040fc810101ee10bc02d405d891e035411f40438e261c4424484a709b2033c1688d331a0e1f143e6877b0d1e099c1348a4f0f421e3c41584ad150a0abc37a804312f200d44c94043806213d4338866b08860f6460440418e160a0a01fc0b509b21544213400580ba017c0208061007e010c00288dd077e238446c817f118a05ec472824f0e760a4c46684910aa22b7c458417b800a003c46e415d9aba03ea08ec57f0a4903ee2c085248173057426240b181f6016a040c69d06a6103408e86e6800b136c00285e30761001600288bd05b222c2002c2c511620b9417588b9118a23641388005116a0204472839d017208ec25c408b873a06d41c4402784f236f2002c027000a2374040c70f11b101fe13883631cbd009e01388d880fb1aac1388afc804f001446e80b1000a2374013871b1189009e020804300ba017c030803f11ca01f401c808b0eda0d8c1278a650a8614fc372873b044a086c73088c90daa009c45e848b1d1e230203ec00511ba17940e088b905c61c6c0e388c5039214c446a8a79157e204c78588c8800b23640ef800f11ca0014269805d00be0104030803f00860ebc470807d0102093c0bd873a800b0ebc47081c1038622f400288b915360bf41b1869d0d8a27c42ff400583de00d446686d100ba017c0208061007e010c464848b075e238446c85e10382097c03f8c5b0eca23543d280050afe384a0f7c05d00be0104030803f00860ebc47088d90bc2003c27488e50cca07bc0e1824f0a1e07dc45e873b117206ac03f8a091ccd07be46c81df82fe231203fc07f00fa0b243d741c78e2a1c6c0e388e08393018402f805d008600fc0208e13187a2a7c65841c7958623120bfc7130791032e1b18bf6818b17bc35940bb972e050205cc36301631c54470401d85f61d2200cc0b1003a267400c80cb0bf612544b980c513ae134c480894301722e7c41d8035125e25fc05a8b9113b234b205cc0b10196275c4a189010032033c00e899d12e60b1417f8301125e259412f83471a3d007606585fb06ce0072058c019017226244b98655006a17642bf897f132e0074058899d00d6365c4aa8a67181a354c536868119bd02c628e86391abd006600c801d056213a406580b10d821af417f85fb125e26242bf8ab302fd02c600c801d056213a406586a90162250c55986c50bf626242bf80bb039224ba05dc9890afe265c00c8ab30d52250c34d801d056202ec27480cb03ba267431c81c70606099425f89550a02369a062c6bd01621b1205dc0190562006455980c5125e13a405d8a71128502ee05d857f0b36) (ReplayFast.packedGroup 6 0x38c6d1806b180900ce019895912f201260078713003100ce0d989790352259c0198519000e25d45c6804912ed06ce0d48967001e00644be80070dde25d20d4c00f003213a400086c106020842019c00712ea000401989670352248c47a8979001e13a400c86c10cca0c0417c8d65126e18440d941a9800200cc4b382ff02c900ce47a80010352248c17f829d12fa1afc01986c0853b1b6c0078376835302d40038975096a1ef43e089eb0f060a744ac82dd035225f44bc860f12ee01ac252800906622bfa14ec00712ea02d425a87bd13d625e414e8ad712f90a760038975016a12d43de89eb12f2183c1278976842f20cc6214007801e00640038211842e2562003c00f00021abc00381f712460004530890d11ea0844399893684231abc667800792f60004530829d00020bf46b388f5121a17e4108893704e2233c0038d831e1e2a0c1bb429d924625ec0008a61121a179c4b3801911ea1934170803b09c617e4399893705ee25e4332829d004e2a1c0d080c9184e173a14ec979001219041278376850f0f2c13f427b84e613820dec24f0dce1b9431281bd072e0e740bf898d0b0a00e44bd86d51586340c4c2899f19be25ba0dec98d1326198401c897b0daa117c53285451586340c10d81bd130a267c4b781cb0ad20ba45468fdb127d072e01c804118560c9c22781ca84cf245449f821111f90966093836b052d01c67d3840100e108f60f581e9061d051e13d814683e3000456d41c5800214fc2748a4111be32ec371418d80da13020c4c1891211062e2f588fa831317dc4af415588c6105209dc2f10a6904161d684ea81d703b418740d38276170a065c6e30dca151c52f40c781a608e2042c1db0ed501be0c6801c80bb05fc3ac4041872e0202016c80d0ea6204c4f982a50999005e24889228003005c0008ac3049e0944071802d00de17e40f886a700321aa434e80410a3229941b286e50c4a08940ba80cb16ee097c3ba874b14b61ddc4f98349066e01741fa80b50965017658485eb066d010600b80011586093c12881db01c600b403785f903e21a9c00c86a90dce1b8c558876d066218940048d5d15520e2c34b8d6b0fd21e0c5ce8a4b1d8a176446d8b0880031a9c0f8802d010a0004001c1c103122adc0c54001810a005c016806f0bf21a9c00c8001173a25c4490890b0f8600240e287c50fcd0006042802d00de1a9c00c86a9000225f4020892280030214353801910921a9c00c855103e2097c042802d1b4601bc2fc86a90d3213546488c8f1bda03ac3e285850b122a640008987131e245c00585fb0b7e05e4143400189aa293c54287a10aa214740b08d2d02aa017405b800304b21ecc3ab8000810b1a9c00c802d010a01bc07e8ab70bf207c41bb8105042223fa042c6990d3a36b411e86a700de005c17e802d1b4617e40f88019010a135464887c50ef61f74527882b018e00245d2834d02f2099c6fb40c787163c5437a857f018d099e34c869d1b5a00b45268a59015234b44ba423d8d4e01bc5d042178e2625e2101c70d0031010e11c81b6802f01bc101821703e200b42fc82150d4e00643548909121a23a41c28abd09aa054c62c82850e1a002402180171c41085e0f8806f005a17e43538019042210644784215921623cc108c5e70429080e016806f0bf207c435380190d52070414e8217040623cc5ce84dd0f0a3164386825f001225c4015892084071a9c00c841909aa07c43538019070a00b403785f90d520844142825f0fae1bec1018785066215442528979047a044a108c1f1038200b42fc86a70032010c4ba89230afe16b4004802b0e1a25f2021c2d1019e0e14368855110ca341c3e287cd0ef61c4c34982670fba293c3c7882b00862a1415786f50a36147c2e3898307ea286410885a2842f17e410b884f12b223c44ab895b0f8a1f24368855109b20fd42bf85d90c8e1f7452787ad103e323c2d185a7035a111c28f821184220c0a14ec02d00de17e40f886a700321aa434e86991b5a0a7410b895911e2255c48f87c50aa22c9412f82a70cee14642bd895d0662318a14ec6990d3a36b4037802d03e21a9c00c86a9070a0a743868202853b1a6434e8dad005a01bc2fc81f10d4e006435485bd11be0dcc198829d173a3ae214ec019070a135451a86fb0831044e42b811312e9054e55e890311d2022459b81528313062448b42538b0a159210ac1ab019e137416a8b9113ce1f343498d1080df1a9c0378da5042a13a434d889704a614fc37186e70cfe0a7210ac4e90d36085407f8896842b2fa4037c50f00de0bf418086a7003200b407e8ab703e2062c0c4c8ff0e6624b2037c6a7005a143c6d184e903e2006436285d300de076c0c48251010a0ddc24885c90fde27cc3bb882d09a21bd41518a6c831301bc27486c50ba61a9c016850f03e2006435485fb0312062e00c8377020a03f20c4c7fb1d0901be27486c50ba6143c01681f10d4e00640378377035604143fd80dd11fe124426e88aa820b06ac00c870b0aa2124447d84dd1e9a1bc4455406f8a1e1a9c00c80fd09d21b142e9850f0bf601ba042c55105b625e2037c6a7003200b46d181f106ee1544248806f0e1619944c385090afe1fbc4f98777105a134437a82a30e7901be3538019005a0ddc24885511b4607c434c898311f615fc26e8d3b1e2a323c32f8009111e))))) (q (q (q (ReplayFast.packedGroup 6 0xa643e287c90f5202b41f883eb0f4227cc27a816302aa108c11f87b0807f129c01a81a9001e00643858929007e23ea027c00f00321c2c0f9404980020bdc1c880bb057a0aec1a88141080a02540dc4033856207ba018c6db0349006e0828d34800f006c0248007001e006c0188009004e24a46cb804f12da23ec27182930066122c00c855118b224f44fc8ae0809f0a4c0078019000213a43608a7105fe071c49e40078062002400d8027001e00640298293000e01240e288fb05ba218c199826106fe1b4c4b683dd009e122c05a84e30ef21e045298a490f22296c759830b096203c407984f102d20fac37a8255046219c411b40538036003c00c8713003600c4004833304c2009c4c188fb05ba07c4500896c809f25b41ee848b14ed00c600d8027001e0064000802b00d6103403d85bd15b6038c31280330062014c6bd825f0e26260c4c588fb12da0fd42c080b509c60ae2018c00f004e00ac00d83bd0032013c01883b8809f003c0008adb1b1e0062018c00f004e16f4018801b00322d94007807b0066122c206862500d616f400c841904a2083a018c0010ba6353c547401b804e003c000801b005601ac206807b0b7a2b6c3128033006203744af88f1123e25744ad85eb009e255a06ec07b06a602ea018c00f00f600cc206862500d616f40008adb0056014c018869504be03e448f88eb124e248451983f51562138c3f185191675014e49e893b123624e447689350bd6013e2c08234806301ec0008adb0bf2003c03d8033081a189403580e300022b6c2de802b009e00c44948927124a17ac50a40318b7a000456d806b01c6013c007807b0066103431280310002014c2e98a8f0bd61afc180895e8063003c03d80330b7a00c400c405381c6094466f404f92d2013c4ab403192b623dc55885191649006e013800f052600cc24880270012014c00d8031001e0a4c019801901ba2b0c49288f712720b2c79780cf09ba1f4a06ec02700a6006c5618027147e174c0e184d3001e0a4c019824f01ba0062018c00f052600cc1278019000207dc54d8a2f09a6174c2fc803101bb13f44c0403185fa000454d8a61006215bc0ad8a751445006e00d8001145e2a6c2cd8a128037000456d800f0526006400486d30036248413085f9009f093c4b5858112da1e943f483488037003c1498033049e0064369848b003623ac47c88fb0be2062c1308e2a8037003c14980330916166c12781db00321b4c00083f509c6013c18086bf04a2174c06e80b50035013e00782930066093c0ed80190b362a3c24586d3040e0374130804f1222189c50a40dd89c6122c2cd8843124e2a446e18a33142a10943ed826d016606c2029c29311e2002400780010066014c6cb895d01ba256c4fb80f5031210f44ab84e3001e13f400c41b18fe61d64305860d04d60386210841d01c103766cb895d03b6003c01988f1109e257c00c86d30b3617ac313858101ba10f44ab859d09c610943ed80ad01661fcc0d88a0f084210740f680e183d2010a06ecd9712ba1604478800f00321b4c2748a710922154426e86331265014e007803311e2257c000891f00a6257407082910bd6189c2c0823501b90a4646f895a81c323c419880e112b60a440e289568523256c004891f04c2122c14887790b0a155a148c5c518fa275c48440e1923e23c44af85eb0c4e160407082358916083a070c00101bb2b6c4ab4053923e23c4007801900121b4c2528b8b03e2116c21e895712b602d4271805280d30fdc28d8b1e804f03844b8800f052200cc24580dd00d218ec02c898711fe138c11a892d13b602d425887b7143a17640298953194e0be40008027014508d6007829100662674070897111fe138c06e8069130e1764179863b091615fc11a87c5178d0a46070803481bb0a44269806901c225c44c3800f133a00d42bf85d90066122c3fd80dd16610a464a088ff01460abc14842b9891632f2157c30100021b02148c069130e03844b880011536245c148892c843b0b2410e40e191fe01a44c3800f000236942748ccf03ee29043608941125a174c162830104be245c06780dd0afe0382034c00f1b4a003c157800114c2245c0348971199e07dc001894080d3003c06e800114c2245c2f382af1b4626743fd8c910f921dec4f9882b0dea173c1bc81a10356250417b8069057223fc496803b016a0b8406489a2855f00d4053c001014e290213ac275137d0a9608d8140854708e43af42a18aca1fa41508aa4853b203c4068883137a0b3a0dfc5e5037e1aca146c95f05a624f210ec3f3036d04fe29f8125044e016c10e84590ae204fc22e84bf021637fc3b688e684231a7c26041b383760e220d4c00f00670a744bc821103520064003897500021c4c1bb8959094a25dc2c08033153607dc17e84d312ce17e445f4033842212944bb81b3001206a4019890d000e25d44918261196217b43f284870f060a3427485f8851b00cc486800712ea060c00086c1058a0a3405488970c9908461bb8211066206cc0048033121a001c4ba897906c6093c4918977030632c43f2878316b60b8447a4211842200620d9c1b306ed02ee00082f7150e0e4405d8aae853b00cc48680070bb625d20d9c019006624340038975000225e40158adb00d6248c4b38977030632c43f287830e2625643708391126e26ac47a41a98032) (ReplayFast.packedGroup 6 0x126c5a2811b002204e404d816904ad009e013800b0002012c13f81330c2e0c9c0158adb1b4e0d3c051402b800231b4025802b012e015c099404b8056002c0008add0b2a0c94025862107c2020c52b8c64810700ac0008add064a1654025862107c209cc27483a2809700ac0008add06360c94005804b14ae117c4d9805b0442020c05186c90316004a041c00b0056000456e83250096295c044404b80022b74139802b0096131408c808280970fec1ff804b09d2130400080aa80970154594865c80570004013800b009a2b74139802b0c260cac113866f13a6012c1fd83ff0cb9012e2628125010500ae000800b004e013456e808701ba00ac1fd804b00b50376000800b004e013404380ab95ba02261398082810f00040058027009a16540438125024e047c1958619011212ec0078e7f08f211c42b940898002002c013804d15ba0a1c23b840e810f13a4411404d84fe2d2c099404b8d4209fc1f08ee2804f2ca40518027009a09fc0058b2103f2042c55f84e91b4e012c25f404d8002002c590810b15ba192457b8087065202ac274811d097e01340f881910112388a055c02703f2369a052c4911fc6132a044c001079a1b02043c02703f2369c000800b1642192456e809700af13a4108402780162c84000802700ae2b7404b832e80af009c005827304fe020c63380a4804f015c013845f08a2187a013c00b00ae295c590810b004e2afc6e4832709d209fc02584c280af002c590810b000213140818086804f002c590810b0002009c0998dab009600ae27484c2804f002c02d86a11bc2028a005cb29014600040158321001619242be8add020e014404b831706f2012405d8abf072e3b9c6d18019004e223c12f84910d2e1c2c3c7808911f5002e0158323000231b424d832115ba165c0a18057056e2ca4005402b800200ac6368597040202ac0d28e73048e39e433e40ab81ba00ac443809b0402165c05583511b920f1c4e78459189a15da005c00b1c3902ae01580dd0402165c00a8049001e05bc0eb8bd90385026e100866f03bd00ae59480a3005602ac0008add0b2a10d418f8623022611c427482088057012405d839701ba2afc085802b000204cc2be8da300a20de4447822905cd00ae000827315ba00ac1a68ee7110e026c097402b8056028a0e1caf11a490376000849b18da037424d80ab18e210dc29985370a2e37240fc8113065a1a847d140dd9652028a024c0070092333c0ce404981ba009c00780190e1a00d40e180dd004e00dc0e382790092255a0e1c00f00320374013803712d600d402885f90e1a255c51f81c30ba6134c27e41c781ba009c01b87c3009e255a0e2c26101e21d6c7e241af801225420d4c0191335010e210841d008506962cb88ba81731a7c08884010171067e1a98abf072e2ac43728b130a8e152410d81ca83370d34139829b052e0bec0cf418b82720f4a0b4cb45080a05140adc11b002101460d4897b00a2256438d897881eb1f2c68180f506b219e2058c279033601d6152832e80a301d42a6897900a2197c0d4897b0bba02c447a84df0f3901d60ad8169031625fc4bc8051035225ec38a897d02aa2bc40d28051031625fc0d4897b12f21c544be815515e225dc56189750afe056c4918a8d126e097c2ee865f035e1fa44f987dd0f4a204c57984870d6612a426989671582227c03a41af835225ec2ee8aa6834b19e40208cfc82ab093c70c414b9dde0ada089c24b029611e400640b182b605a2028c979016225dc02881a912f61c3c4bf81150e0a153447a889b1b1502c60aa824f12f9017e0ff81f900be00342158b6b01610146028818b12fd02ae1c9839480a30de41ce839707420e7c4a4800d01561b6c561824f12ee25e433080510906297c0898d0312cd01461ce893706f2056c49181a50a7e259c02888f4834b0e7c32b8577078e1b9a055c937035225ec0ad892312fa02ac3c3889b1eb1062e0c5897882b7056c4bc418d805a1aca0bac0c3155d056e0d4897b0e2a25f4127836312ee2b0c4ba817500fe25e43b68d0314422754532896702b606a44bd85e9126e23d404c82d905f61acc486881313e632da0c5c1a90e1e25ea0bac17512f90626127865b144105d63b68a21044a29920b4c923035225ec17288f482c70e0c11b415d8d56192c04e415b835225ec27288f482ab06a438a897a823b042c0c640f38daa1e9413681b081c702ec49f893d01c602ec49f85f3007224dc079893b0daa14fc38d893315861db4558893909260572079c0bb127e178c07940f58a7e349a079c8ed017624fc0798ddd007224dc07a89410f9601ac32286851262357449c86d9023903d605d893f01e61c5c49940f3957e24f405d893f01c71c544a040bb81ba250405d893c81bb1b6c00340bb8e16003c4a140ad806e001a04ac6d50eb6093203dc96f09160a9a031c1af07020aa202ccd29043d013e027800680a7097c119404f801e080a01fc00f00323f9c01bc03f009e228c00780190e16129c01a803702e9013e01f800f00321c3436d804f12ba23c426a8489094e000401a81a90af613f42a887690bce02d40318908809f0004530848909aa003c00c870b007e262c2538035156e13f40d4403f801e006438586db094e01640008605009e00d40d4848b0a3a00fc4fb84d511f6218c07e8ab7007615445e382830ed2)) (q (ReplayFast.packedGroup 6 0x63401f84910e0a1c0c0aa8af10102249c6ae82a6831b246c01f84910a9a01d424988eb09be28b43bb8815024a2b0c08f86b283170984159417f923e0b9447841658ee23d4a09fc2ef02c9027609f87ca81331aac04e405580aa0262025c1a5009500462768010802713b4009417389da10ea028c51500a105c6286805082df14e4028416d8a5e01420b4c49b00a100ae36a802a82cb09c411d413f827e340a0adc2d7037d054e24884fc8133089c04c414b8eba020a010c0210619007e00f830282930e64563414386c611aa091c66f0245050636a85b682670a340434101820200da097cfd9010d04964148074823f05cc03a411d9fae06ba08dcfd50121046651380a680f71aac6fa4001800201ea089c00103790176000805c822300041334109800205fa083c0011409040e0008c6e820300041dd40fd80020a5207bc00110a9037600083b28177000472140b380023a22058c00117e502b600082128157000418240a780022452051c00110cd026e0008960812300044c64089800224fa043c0011325020e000899880ef00044b74075800224aa030c00111f9017e00086ac80af0004301404f800217f2026c00113090126000899e806b175c2bf84910a4a136c01a403989b6063201ac7a5054100ce0008ddf127e04244b0402580e601dc1d38279007200cc69a824501610066000801916be09e41d386ab004a0b0c5d78241040a009c5e680350629006613c83a70d560094161801902e2090418e83de803300043558025003200d60ca8e86803309e41d3832f0d560094161803900920064795803480931aac227403584f20e9c69a4025874e09e401c802500ea0c9a012c025074e09e401c8035048a00ca01ac3df040a01540a04025874e09e401c802503f6152a012ce2f00330c9c0ad832e800f001c1ae80391a29001e000801900a2368c03086cb133200d4578867507562cbc0038015004a09e4355804905860af40dc82f51dd1012600c80510d96368c01a8af1004a19cc04340258002001c00c80510d96368c01a806115e20eac0268049130e11bc33a8999009e00941398b61064e03dc09c81f900b60ff42e1819904b60f4c72b40258002006402886cb000e01244c389990d1a24b402b83e907fe0dd401288fe80af006402886cb1282368c01a806115e20eac0268049130e11bc2e1801900a21b2c4968007002a368c01a806115e20eac02f8057042d017e00c80510d9601244c381970002006402886cb13320b340038049130e2cbc2ee805f0d66134c7bc8da704f9017e000801900a21b2c4cc8035165e177432f868b1369013e00c80510d962504041806100be000419880070032014436580610092261c04483fd009d0226000801900a21b2c6d1892d006a018457883ab009a01244c3846f13322cbc2ee865f0d1e1a2c2e18179051220c43bf408380020064030834d1d0d001e00c80510d96368c01a806115e20eac0268049130e11bc33a8007080a0244041809b0112250204dc27f05860af40dc81d5039e16fa044c0010032014436580611b4600d457883ab000e09fc1948999165e177432f805f11fe1a2c044408381060246000801900c2368c01a8af10756001c13f832900a21b2c4cc8b2f0bba197c34586ab1282017c47f808989be2baa003c01900c201443658da3006a2bc4024898708de051407b81390202001c10081df177611342bb404d8d321a7c2cb859502020132041c0191b4600d40308af107560524381405f800202444cc40498002006402886cb1b4600d44cc806115e219cc02b80490032368c030803515e20eac02886cb0ce60c9c3f6832903f203dc09c805b1ee2250402f800101062662024c089009205147b8894101230b4c1668963069a24b2044c00100320144365803513322cbc2ee865f11fe137c571881313e62a9a024c01900a21b2c6d1803500c22bc41d58673058a01244a086ab057a021e0a48f7080930004024899881070b1416983d112c5017e000801900a21b2c2cd803513322cbc2ee865f0a1227cc40986b309a63de429e857480af000400c80510d96368c01a899915e21a743b18e56809f3724743404b8c3a017c30d404985a60b344b18a6f125900de0008e86806b00646d180350712006401a80611b4606ec3804035800200640308eeb1b4500ce35583da8033000401c8e42802f139425684af01660c32007c0910842107401940078b1e2ed40a5400384ca274445940018002012c00181f7000d002608886e6800f001c01b86db001e2e82001c009000600d40538baa8013000c01a8001014e17d45204003815a014402580030012003c00c80491242005c2a88ccf09d223ac05d8d9109ba0e2c4fe81528093014400780190006002400381610f8a2f1c7f0800f0032000c004800702c21f140288bc709a61e1c130804b0002333c36080bb058a0c041c589e502a500fe01c80508057183411e860a801715fc06b40038002001c0ce803700061f0c1808164800700ac142800b007e13a400184391965000e003802b0db6003c00c804901760a1400180fc8057003c00c80070e16012c4948007006e012405d800103ee00d43e1802a8097003c00c80070e16013c4af402782da1b1a005c027001600fe01a80490176001c01b802b8bf20852013c007006e002c3e1803e8017002c013810b080a) (q (ReplayFast.packedGroup 6 0x1b5424589d501ae04243ac87db011206bc3d2875b0fee1fa43e281dd0c4a028c14281c1009228ac15a866117520d5c2d2804103d2061a012c025006700247f0402593da0092016c58500590096083803f001207743128d9713aa035c33c82e90946036401981150cbe009438d884f00422572022c48b0fba293c3fa87a5005e182c306826d04d605e40f4804301c63aaa012c1071b2e0364019804904a2045432f80090946275406b82e90cf20774312803f12be262c01286b305d623ea012c8630916203c4068025149e1e941a580450a3e09b400b88fa81b3256c38d89828067041c01f80091b2e128c24589d501ae0ba433c80d90e3617a44ae89330b0209943d2880f00661aca06cc107007e00246cb84a30916275406b82e90cf204cc06c880f00921aca071c51f13dd03664c5893d0b023dea06bc1dd007e0d6413986e714ca086c2858d4d07860eac008809681a719143718a370252163c30e861b0432280c02d4021891616142ec813d07ea2b3c2d1826d0a3e06c43ed400587de008411f82b10a3e001466340b98916147c6ba40478c4205cc1118802805f16044dd4015808e09ba005c35904e629942858f49018633aa004c015139a2ca40048107113e0db4086853f0dc618943258d5d0232003c01f8331158a038c017809b009a06bc030837b0db2002a017c0f70092357408c80d90d661f7454c880d0e8e0a244de80d30a2615fc38d8d55093e05f44a2821d02c9005606b8b110012041c29f8d03113e2e2c1b68121166a134c00a811901c600bc2f180eb0d6500560838d0301ae2c44004889f06da048429f80ff0dc6045400a80b881d7204c40689f3137a0f8c38d80d281af041c06b804d0bb200fc24880910daa14fc004800f010e141c6a5815d028d03663c3880f15c608ba06bc1071a060cc429f8009001e01ec024850702ba156407b86b3101e204c40680e3153227cc3a9825f05160f8c054871b098a121c51240b98ca22c4c05c40bd814601640488661005502c636c80f11aed028624e89f500c5005608580150d461a7c5c586ab166a12dc05085c117e202c408740b9898a0ffc2d980bd01d501ee16f817e805f002407b8061019e00fc04886d50922003c12f825280371b6414040098012041c00d8d0280130024342807b020e00fc01780f505d2038c13280b90122040c0b140b984ca012405c895b01f6257205cc71b06f6035a004c53f0172002200dc6ab04e211a42a3836b03ba045422e845919c62edc2bb855d0abe041400d8b1d1c8a360c06c8f0f0989035e33c8983129e262c47d893d04ca160406b40d383ca253a05cc46906b2064c32784010172034c262416381360dec36a80d700c101ee68184690a8e0dac0198271058a041c35587cb022a11646718bb70aee15742af8657163a01ea0aac38102c5038636a860500b2028c30580e10c19037e03b848b0daa181402c80a30e961d6c6b587f90fa20e34306802b0a3e037a095c089025606ba09ec5d91429047e13b8dcb00d901c60cc813d00e1046608c849302de01d208cc493011103b614282e3023103ae35586a4812b250400c895280b31894079808300b21f2c03b40598c4a016408f80f301060244043862d091203b40c680910b0a028c01f86ab15861034371811505d227b408286d50136146433d80750e0608ac19982610a9a1d6c04a87d106fa331c07584f481db03b40d4808701e6020c0bb811e81db11842448091010e18ac316811f01e6020c02c80a30c4a00fc3558ac3081a1b8c2ae82e913da1c0c36a809b0a3201d41bc8261066605ac2c28795038a3acc18580ed03d605520c6cac3020d05de3898ac30135025e009809680b3016407980830b7a047a02cc05902ee047a0b5c48b091a1d6c2c686090c0e0ac418840598cf205ac048809b031a14b408f80870c5a18ac083859b035e01d4199808906f601dc051803f091616145728f7d03160edc3bc80b7035a016453d418d823e03cc4f68082822300fc248811082d718940b5417781e62b0c0414171978a01820b7c2cb00c105ae07987cb0105059e0d582ac82ab01940aa41458a3212b2055c0c3028902860b5818f015602820aac62d0c5606da0a3c25f011105161e18243004d04de37286e302de297a095c1091ad901460b889a500a1047e04880870c4e0132087cdd302ed02860a380a1057d03ce0488629010d031e28f8020808312443af876100ca00142658c7b018d003e007891f00ea1c6c4944025901e03cc406400f824a24a4020800f15860092020c0750926178c0204081901a161c3a98a1d0255010648d8075007e124426d86b3101a1d4c47580cf1b71009608f8075073a1aac01286b3058a0454508876304922ffa012c07509be23aa007cac3001e055448e839700821c04381847901021f3c01281450019003e040800f02ae249a007ca8d073a1aac38084790cbe153414f86950d2609743478925023e203c3fa87a10fba20544068843007e189c3068c470b4a079c0b3820d083e10840078d0f09ee247413680f3061207ac11f810f045a04dc09680c90035055601f86d9101e05545488c7682ab00fc55f89211f6a2e02040c81313e6203c3fa87dd1236210c01f808115860e5c08f8fb5124a093c48e86791aba249c3978c9918461e9430689c9142e2ea424c81e9054635e2040c80f024a) (ReplayFast.packedGroup 6 0x21c04480430122198400d81a9007e124436a802103c601d2012c0050112008403a825f007e1b542488d4b010d0086002800106c6044a00dc00500860244026801b0d9e001404386610afe0004004853f09221544558812a80370014021804d0afe0244044800100c23f84067802105f60144019810900350086044802100e9006e368801a80431b3c03080cf04be01dc7f084890ac9006e2a880a4802b05641cd83d4801700046cb804d06c6044c0d480510da202140488059001606bc03b80a31fc20082002c001002a1bb401f800f0eda288428c8625004a2b0c0c48d97000a14fc532801b04a201fc174820b0caa2a3c7f08bf9018a203c3ee8a4f0f4a16ac132826d04d624e449a801711d90096000800f0286288417d802b004a015402d402580020054007876d14420bec091839f074200341cb836306c2096409386a11c4e3e6c5c98bef15e21bfa007c0011586005400786ed00d203b4012806b04a2026433c82e904c2019c32a8fe10f4a203c0624067802a003c0358001004a0264174826100d219e412880ed0196340c29f833114be1174033880f01ee0312035c001002a055c012406980020054012802f8d5628443b181b513be2d8a012c015001e00fc08c8025130624f412f80490afe010c4c586d500d625b4097848b134d00960358fe1002a010c128804902320004007803f0dda1acc4078813101a1f7452789f30ea6195401780b9004a1e9436a8981127601a451580db093e127439d402f8fba00bc6ae80d480d7046400a8001001e032c55f819f009209446ae86791a0614fc1988a5f08ba019c40786b309a60274263406795321e9414584871909019655f8000808f00041c88d04806700041b182730e9202ac541401580663a8c00a404195860002017c02f12d100ce3878861002b00045618014805f25ac49087c31b8d002e000800b15610056000824f009200cc36d8251008225cc32a898903a22644023892f002a00bc2818ae2805f265c000880f101a1f747be8cb112aa246417a8480802b24bc4c489971322189c43789430232097c6f7880f0fba293c54c82a70f4a02cc318802f093e0052023c03312e6265c313800106c6014436a8047181601fc17780a902f212044e38a1712aa1f6c3f1834b0fe61d6452d8a0f179e09b40f480c6808f1b544a1880b005a1aca020c033008e019438789831cca24a40af804080cb011c0008063831201fa023c033008e1c3c288404780921acc387804680a300040b6876c808f24f4732898b0d9e00b2020c00112da24a44c580470a32010407e82f511f62a3c55d40478002160402080fd04c20bd44a78a8f018a244c1a9880f03061bac3ee8ed88087093c000401581de0052020c6cf0b0201942d0400b8a8a0004127800b14d100ce0008ac30012000455f853f156200ac0198251009219e43878a6703a21cf2019c001157e0124004899702a6262a015c53f0eda0002004c0010a7e2ac455f8169026e2b0c681822714fe297c0288800800300cc0008042800712ac3064001820e00fc004804100ee026c0008003001e16f408a864b035e006c32f80590122161401540438002000c083803f0b7a237c5c580470082022404d8107000216f40d7837b11be0cc401f801b0006003c12f8119010e002403b848b012216143a5818b038a1fe405b80bc8083000c083800f00f6000401f80090082255c4af848b0b7a237c2ee801b128a0cc43598261101e1e941538a4f153233944ae81790085010608380630006003c03d8001007e16f446f864b06620ba4020848b0e36262c2c2818b00cb02d447d40638006041c0078001007e16f446f801b06622e2c020871b127a018c4c580478c8a163c06986e3029a19cc10c804680c7122c2c2844511f5010e32280790dc60fa40a240418012128a000c10700820134000864b0092040c083864b00b200fc00480770916000c007820f00c100ae130848b014630d43ac87950fee1edc05880b900550006083803f0012010403b848b009a026c0518003001e022408c825f000218140358087009206bc00d80a10afe1d643ad837b06661f6c3bc879505162d6c1858345015e330c163876f00cd00060198107007e010404886d502060164001800f0112097c08c800900ee122c026809b014600043ac87750e961e1c3db87790f461fe403180b900d2050406b81b703ea09a403281550262034409a82a909f606b402140d7830a0d0c53d4041820e000c007807b0092010401986b28083041c001800f0082192c0ae82e904c2094433c803f0012203c3d2848b094501060198003020e003c03d803f0dda0024020806b1aba006c02486b3101e1f743a38655101a1d4c40787a50afe24e41608a2b053903565de8c49128d01060018107001e00fc37680090caa094403d80490d66203c40687dd149e128c05c80250eb21b544c5871b12b9009602480f904be098c6db82c6800700cc001400593aa035a001c107000627b40128009014601dc0268d9701220774312815d035e19e401f81150cbe0082001c0250112041c01f800900ee122c04d80a303ba27b46cb89d50c4a0134048810301ae1b540d7810906f61e943ac87750e961e1c3db87a300d201041f280a7151e300c00181a3034e060466e80d500090106012800900ee041c6cb8091010e27b40268103007e)))) (q (q (ReplayFast.packedGroup 6 0x2184016c65f02b500a6083800f003a00a43848092805300e403588c70161008e04f802d1265007600e8083006e003c01d8039002e02bc0618052803f0e4c0ff80bc803b00dc007803b0072005c037801d0102007c0608023010600fc0578397002602f403980268047003c01d8039002e01bc00f80c101022b74011805f007e02bc00981390165008e0078017003a00e41c88aaf1616008c0e683ce803f007c05f400980520022060c11f001102fe0cd800880df01bc00440bd84f6002205dc3a5001102e613a800880fb01f400440b381ca002200ec01d001102c61b48008815f29bc004406d80da0022056c13f001102964088008803f0d54004400b8016007a051cec90011028675b800881371194004409595a60022047c33900110216617800881032ff4004407f96de002203ccaad001101d6177800880e302fc004406784e20022031c29b0011014e14b8008807709cc0044039869a002201ac1990011005e17d8008801f00dc007803500761c54033400f806a003c03287150a21003e0048083006a0b141388aad00e2133c0048071010600fc01a82c51fc2005c031800f005600cc017857f01560214029807f015a00e43f44017801201c4041803f09223f84138804900fa06840da839d012a1c540558389010a218c4c1896d11f601fc128865f1cce14743f487b907ee005a038c00901061aac01a82c5073a22dc03e8aad00e23b2409d806d03a600546c140718012020c024803500fa068455680c9007e1ac405582510922279a033c8fb05da244a032c05505b2010201dc01b05da010200bca4f0fea1b74032802507de09b413581e90472005a010c523004100d601a8083007600da029c00900fa055c029403b8082137c01f8491005e177401d846d00a900ee004802f0bba01f40ab81a1015a291c04d4035806200d404185e31fc21acc40687530e2a002401f896d091628940fe8d68806b00c40048083006a1c542f188fb09ce1acc4078813101a20544f989bd152a019c13882ef073a01f4556864b027e0684064808515aa399c0a7865f01ce022c01d891280cf00fc4a7893d00ce099402184910a81019e4a7893d11f6244c1328166806b020c0338715007e260c4a7893d04ca00d2033c009009201f432581a104a21c5447d84e70d663c744094053834202b404d401989220062010c3410041010e00482fb0332054405f8bb500e1005e0db8527002d002e1428009806e002c08c8009010e01d4028808302ae02dc04881af02c210fa005c009010600fc043807500a2124402180b70112097c00580911a3a10fa005c0090106010c05b8089007e124403a8051001601dc28e807700c23f8467f80cf16d21eda005c04301060e5c00486b90d3a019c03a80b70112097c183803f001612442cd86ed010e0ef42538da700f2018407b87c50f9a033c052878f0bbe02e402982ab15e219cc37b812d02b215dc1c7847d090a1e6c64384410f4e0fe2033c34f0e81010e004808700ea01440d781610fd2019c00481af0012020c0ab808900a201d40b087c5008501e60ab8089008705c401f400b8012020c01f808700ea0134024857f001606bc05b808904be124403287e90086019e5e0809080870024043808300ea002c0d780b7011215fc01f849104be01943f483970d722c1405c400b80a218e42bf803f014609840b0833d0f8a1fa4248800500d201e40338185104202c43c18021179607d4005808f1ac9002e03080f701990026041803f0142010c005802f00c6002408c80550bba136c05780810d6500260508083005e177402180ab0012010417289a08143028438a88fb010600fc0598095016e030205cc1b3010502de0ab80008033178c00c40b5926624242f181c8801300fc02c84910b0a0022057c5e3015d02ce0b0885080d70e445a94005987e01aa001c0050005011600280e880730014022402d800a00b201ac0050069006600280388003000400c405d800a0172058c005075102be0028524815b00040ec40ab80020402052c005110502860008124813b001439e409b8002052a04cc00506ad0256000811c811b00145f140858002046a01bc001006d020e00080ba80ff0004716407b800a316a03cc00519b901ae002874a80d300143ad4067800a1a5a032c0050f49018e000886a80b300044c7405580022502028c0010105011e0008962808700044964041800223fa019c00112e100be0008994805700044c34025800a1832010c0050dbd006e0008916801f00044a9400b8002098412f89531282192c00c4009800a00044c7880f101a1e947be825f0129001e40b8005800e00060008ac3001200ac002800b0013000400d80210a7e2afc5588679001e029c03a804d015a06bc1308087001212442f640218002093c002804d00ee01d400d80a7151e021c048810319621f6c01081a90caa00947be8099035d008600280870036029c0488cb10fb61fcc02c86cf010a283c0f384890036029c65887db0bda2c5c7be825d0112011c0d7401b80820014000801b004200bc0d44021800a00cc010800100360bd40248009092212040d78043005601d2021c0910d9e3f2c043403380ca00860028077009a021c332804301221224000801b05ea15fc0248481035e0084028808d00e90086000855101be0984031807480370014026857f0092) (ReplayFast.packedGroup 4 0x4400c80ab010600fc00b801b00fe00d4021810900ee122c28e85df09aa1ae434e80a500120284042833101520fa402280070f561a1c208401b80320044007801701560224041803f009a012431c857f0922013c03080f7007a033c5c889e70f8a06843ee883503c1006600780868027079c04c401180a2003e2f18037002600bc0208011006613940078083003202bc03f8023003a006c3598055102627cc65b80590b1e11bc016804a8023004401b4013806e003c041803f003200e40578397017a004401180c30172026c0098b8f09223f8438286b30a9a2782009c019001e01fc00f808280230064007807f01060e5c05e817b015e00e401f828f07a6045c0088013021601b404d8da7107a016a011c00f00fe2fe400ec00f007205d405d4019803a0064017871b008d0066011800f003a00ac2bf8083016e01540328018804700fc041401d806200740078029003e00045fc8717007e12447f086b30046003c01d8039015e0e5c06180bd118e018a018c01d001e00a400f80010e2e00c442780b480630074014801f04a2228c007803b00720e5c05e88c700c601c40078397017a079c057801f00022fe401f80f70d6600c432f87050712157c0fd80968063204c4f9880f0fea0094769401f8e2a003c01880ab12260e5c00f893d0712)) (q (ReplayFast.packedGroup 3 0xc02b808f03720924382854d1b15000e03a839d015a005403c86ab00ce05240458035014622dc0068475012a3c3c23b8334800300440078007012203cc041803f009212440008005014e000c00b803b00720e5c05e8c39009e3a9c0138806800b006400780890cc2161403d8b4102121fa41cb80bd0fea004a001c00f002200640008083007e1244024804d000e0244330858501e606bc084805d00d2000c002881b0fee07b40f48021011a10740054001803200440078083007e12440248007012219842c280f3000201f40d781a101ba1fa453987f5054e0084136826b01c1001e05580070106003c0884007801e) (q (ReplayFast.packedGroup 1 0x19840008003072e2f0405e87e903ce1fd40124003801e00642ef86610b0a00fc084809c800300640078001000e0244041807500f20e7403e80c900c2) (ReplayFast.packedGroup 0 0x6e004400c800f0106001c07980910b0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466241 : (runProg 6 (evenMask 217) (s2466241,get4 s2466241 0) p2466241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h36 h43 h51 h58 h59 h64 h76 h100 h112 h115 h120 h122 h125
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u35 := (R u51 (R u43 (R u36 Z1754 36) 43) 51)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466241 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1048,Z1736,(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3947,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1261 121),(R Z2035 u48 48),Z2862⟩,⟨⟨Z618,(R Z4031 u76 76),Z618,Z618⟩,Z1419,Z2309,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z858,Z4148,Z858,Z858⟩,Z1539,(R u57 Z2493 57),Z3569⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3876,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1099 70),Z1869,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z409 65),(R Z3971 u120 120),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1330,(R u121 Z2107 121),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z673 70),Z4052,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1466,Z2337,Z3319⟩,⟨Z898,Z1570,Z2557,Z3620⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3906,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1148 71),Z1905,Z2768⟩,⟨⟨(R Z468 u76 76),Z3987,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1373,(R Z2166 u122 122),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u71 Z723 71),Z4075,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,(R u112 Z2368 112),Z3382⟩,⟨Z951,Z1595,(R Z2591 u122 122),Z3715⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3930,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1223 57),Z1958,(R u51 Z2807 51)⟩,⟨⟨Z529,Z4011,Z529,Z529⟩,Z1389,(R u36 Z2237 36),Z3204⟩,⟨⟨(R u1 Z802 1),Z4099,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1519,Z2422,Z3491⟩,⟨Z1001,(R u65 Z1673 65),(R u51 Z2654 51),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1056 u69 69),Z1744,Z2707⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3951,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1291 u58 58),(R u57 (R u43 Z2067 43) 57),(R u64 Z2879 64)⟩,⟨⟨(R Z627 u69 69),Z4035,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1439,Z2317,(R u64 Z3265 64)⟩,⟨⟨Z868,Z4152,Z868,Z868⟩,Z1546,(R u57 (R u51 Z2503 51) 57),Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3882,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1105,Z1880,Z2755⟩,⟨⟨Z421,Z3975,Z421,Z421⟩,(R Z1344 u59 59),Z2119,(R u121 Z3029 121)⟩,⟨⟨(R u70 Z679 70),(R Z4059 u120 120),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1477 u125 125),(R Z2353 u48 48),Z3327⟩,⟨(R u51 Z905 51),Z1575,(R Z2566 u58 58),Z3652⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3910,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),(R u6 Z1923 6),Z2786⟩,⟨⟨Z474,Z3993,Z474,Z474⟩,Z1377,(R (R u43 (R Z2191 u35 35) 43) u59 59),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z730 71),Z4081,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1496,Z2374,Z3390⟩,⟨Z976,Z1619,(R (R u51 (R Z2615 u35 35) 51) u59 59),Z3721⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3934,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1232 57),(R u7 Z1974 7),(R u51 Z2813 51)⟩,⟨⟨Z553,(R Z4015 u76 76),Z553,Z553⟩,Z1393,(R u112 Z2261 112),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z811 1),Z4116,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,(R u112 Z2465 112),Z3512⟩,⟨Z1013,Z1693,Z2658,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1076 6),(R u36 (R Z1820 u35 35) 36),Z2729⟩,⟨⟨(R u1 Z385 1),Z3957,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1296,(R u57 (R u43 Z2076 43) 57),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z650 6),Z4043,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1454,(R Z2325 u125 125),(R u64 Z3271 64)⟩,⟨⟨Z878,Z4161,Z878,Z878⟩,Z1561,(R u121 Z2522 121),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3897,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1126 7),Z1886,Z2759⟩,⟨⟨Z433,(R Z3979 u76 76),Z433,Z433⟩,(R Z1348 u59 59),(R Z2141 u58 58),(R u64 Z3071 64)⟩,⟨⟨(R u7 Z697 7),Z4063,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,(R u112 Z2359 112),Z3335⟩,⟨Z925,Z1581,Z2571,Z3665⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3914,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1174,(R u70 Z1940 70),Z2797⟩,⟨⟨Z486,Z4001,Z486,Z486⟩,Z1381,(R (R u43 (R Z2196 u35 35) 43) u59 59),(R u57 Z3117 57)⟩,⟨⟨Z745,Z4087,Z745,Z745⟩,Z1510,(R u43 Z2394 43),Z3436⟩,⟨Z981,(R Z1636 u128 128),(R (R u51 (R Z2620 u35 35) 51) u59 59),Z3737⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3938,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1246 121),(R u71 Z1994 71),(R u51 Z2823 51)⟩,⟨⟨Z596,(R Z4019 u76 76),Z596,Z596⟩,Z1403,Z2280,(R u64 Z3220 64)⟩,⟨⟨(R u65 Z830 65),Z4121,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1530,(R (R u112 Z2482 112) u128 128),Z3519⟩,⟨Z1032,(R u36 Z1704 36),(R u36 Z2663 36),Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,(R u70 Z1091 70),Z1852,Z2742⟩,⟨⟨(R u65 Z402 65),Z3965,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1319 u122 122),(R u57 Z2083 57),(R u121 Z2936 121)⟩,⟨⟨(R u70 Z664 70),Z4047,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1459,Z2329,(R u64 Z3279 64)⟩,⟨⟨Z886,Z4165,Z886,Z886⟩,Z1565,(R Z2537 u115 115),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3902,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1139 71),Z1895,Z2764⟩,⟨⟨Z453,Z3983,Z453,Z453⟩,Z1369,Z2150,Z3088⟩,⟨⟨(R u71 Z714 71),Z4070,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2363,Z3372⟩,⟨(R Z947 u115 115),Z1585,Z2583,Z3708⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3922,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1200,(R u70 Z1947 70),(R Z2803 u120 120)⟩,⟨⟨(R (R Z522 u76 76) u107 107),(R Z4007 u120 120),(R (R Z522 u76 76) u107 107),(R (R Z522 u76 76) u107 107)⟩,Z1385,(R u43 Z2227 43),(R u57 Z3124 57)⟩,⟨⟨(R u112 Z775 112),Z4093,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1514,(R u112 Z2411 112),Z3462⟩,⟨Z992,(R u1 Z1647 1),(R u51 (R u36 Z2650 36) 51),Z3763⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3943 u76 76),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1255 121),(R u71 Z2004 71),(R (R Z2854 u115 115) u120 120)⟩,⟨⟨Z610,(R Z4027 u76 76),Z610,Z610⟩,Z1410,Z2301,Z3255⟩,⟨⟨Z845,(R Z4136 u120 120),Z845,Z845⟩,Z1534,(R (R u112 Z2486 112) u128 128),Z3563⟩,⟨Z1039,Z1718,(R u36 Z2667 36),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3837,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1051 u69 69),(R Z1741 u100 100),(R (R (R Z2698 u100 100) u115 115) u120 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3948,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1263,(R u112 Z2039 112),(R u64 Z2867 64)⟩,⟨⟨Z619,Z4032,Z619,Z619⟩,(R Z1422 u76 76),Z2311,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z860,(R Z4149 u120 120),Z860,Z860⟩,Z1540,(R u57 Z2497 57),Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3878,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1100 70),(R Z1875 u5 5),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z411 65),(R Z3972 u120 120),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1334,(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨(R u70 Z674 70),Z4054,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2339,Z3320⟩,⟨Z900,Z1571,(R Z2562 u58 58),Z3627⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3907,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1150 71),(R u6 Z1912 6),Z2770⟩,⟨⟨(R Z469 u76 76),Z3988,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1374,(R Z2167 u122 122),(R Z3102 u122 122)⟩,⟨⟨(R u71 Z726 71),Z4076,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1492,(R u112 Z2369 112),Z3384⟩,⟨Z972,Z1614,(R Z2592 u122 122),Z3716⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3931 u120 120),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1226 57),(R u7 Z1962 7),Z2808⟩,⟨⟨Z550,Z4012,Z550,Z550⟩,Z1390,(R u36 Z2238 36),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u1 Z806 1),Z4100,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1520,Z2424,Z3508⟩,⟨Z1002,(R u65 Z1676 65),(R u51 (R u36 Z2655 36) 51),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R Z1745 u100 100),Z2721⟩,⟨⟨(R u1 Z373 1),Z3952,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1292 u58 58),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨(R Z628 u69 69),Z4037,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1450,Z2320,(R u64 Z3266 64)⟩,⟨⟨Z872,(R Z4158 u120 120),Z872,Z872⟩,Z1547,(R u57 Z2505 57),Z3577⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,Z1110,Z1881,Z2756⟩,⟨⟨Z424,Z3976,Z424,Z424⟩,(R Z1345 u59 59),Z2128,(R u121 Z3038 121)⟩,⟨⟨Z682,Z4060,Z682,Z682⟩,(R Z1478 u125 125),(R u112 Z2356 112),Z3328⟩,⟨(R u51 Z907 51),Z1576,(R Z2567 u58 58),Z3653⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3911,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1156 71),(R u6 Z1924 6),Z2787⟩,⟨⟨(R u43 Z478 43),Z3994,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1378,(R (R u43 Z2193 43) u59 59),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z732 71),Z4083,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,Z2380,Z3408⟩,⟨Z977,Z1624,(R (R u51 Z2616 51) u59 59),Z3722⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3935,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1234 57),(R u7 Z1978 7),(R u51 Z2817 51)⟩,⟨⟨Z580,(R Z4016 u76 76),Z580,Z580⟩,Z1394,(R (R (R Z2273 u76 76) u100 100) u107 107),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u65 Z821 65),Z4118,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,(R u112 Z2468 112),Z3514⟩,⟨Z1019,(R u36 Z1695 36),(R u36 Z2659 36),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1079,(R u36 (R Z1823 u35 35) 36),Z2730⟩,⟨⟨Z391,Z3958,Z391,Z391⟩,Z1312,(R u57 (R u43 Z2078 43) 57),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z651 6),(R Z4044 u120 120),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1455,(R Z2326 u125 125),(R u64 Z3273 64)⟩,⟨⟨Z880,(R Z4162 u120 120),Z880,Z880⟩,Z1562,(R u121 Z2523 121),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3898,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1127 7),Z1889,Z2760⟩,⟨⟨Z434,(R Z3980 u76 76),Z434,Z434⟩,Z1349,(R Z2142 u58 58),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u7 Z703 7),Z4064,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1482,Z2360,Z3337⟩,⟨Z926,Z1582,Z2573,Z3670⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3917,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1181,(R u70 Z1941 70),(R Z2800 u120 120)⟩,⟨⟨(R u43 Z487 43),Z4002,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1382,Z2223,(R u57 Z3118 57)⟩,⟨⟨Z751,Z4088,Z751,Z751⟩,Z1511,(R u43 Z2395 43),Z3437⟩,⟨Z984,(R Z1637 u128 128),Z2647,Z3739⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3940,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1249 121),(R u71 Z1999 71),Z2846⟩,⟨⟨Z599,(R Z4021 u76 76),Z599,Z599⟩,Z1405,Z2283,(R u64 Z3221 64)⟩,⟨⟨(R u65 Z832 65),Z4122,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1531,(R u112 Z2483 112),Z3521⟩,⟨Z1034,(R u36 Z1705 36),(R u36 Z2664 36),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3873,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),Z1854,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3966,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1320 u122 122),(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨⟨(R u70 Z667 70),Z4048,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1460,Z2334,(R u64 Z3282 64)⟩,⟨⟨Z889,Z4166,Z889,Z889⟩,Z1566,Z2541,Z3608⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3903 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u71 Z1142 71),(R Z1900 u69 69),Z2765⟩,⟨⟨Z454,Z3984,Z454,Z454⟩,Z1370,Z2158,Z3098⟩,⟨⟨(R u71 Z717 71),Z4072,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,Z2365,Z3373⟩,⟨(R Z948 u115 115),Z1586,Z2586,Z3710⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3925,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1212 u120 120),(R u70 Z1949 70),Z2804⟩,⟨⟨(R (R Z524 u76 76) u107 107),(R Z4008 u120 120),(R (R Z524 u76 76) u107 107),(R (R Z524 u76 76) u107 107)⟩,Z1386,(R u43 (R u36 Z2231 36) 43),Z3158⟩,⟨⟨(R u112 Z781 112),Z4095,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1516,(R u112 Z2412 112),Z3465⟩,⟨Z998,(R u1 Z1659 1),(R u51 Z2651 51),Z3775⟩⟩,⟨⟨⟨Z315,(R Z3944 u76 76),Z315,Z315⟩,(R u121 Z1257 121),Z2005,(R (R Z2855 u115 115) u120 120)⟩,⟨⟨Z612,(R (R Z4028 u76 76) u120 120),Z612,Z612⟩,Z1412,Z2302,Z3256⟩,⟨⟨Z847,Z4137,Z847,Z847⟩,Z1535,(R (R u112 Z2487 112) u128 128),Z3564⟩,⟨Z1041,Z1724,Z2688,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1053 u69 69),(R Z1742 u100 100),Z2700⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3949,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1269,(R (R Z2060 u100 100) u120 120),(R u64 Z2868 64)⟩,⟨⟨Z622,Z4033,Z622,Z622⟩,(R Z1427 u76 76),Z2313,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z863,Z4150,Z863,Z863⟩,Z1541,(R u57 (R u51 Z2499 51) 57),Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3880,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1102 70),(R Z1876 u5 5),Z2753⟩,⟨⟨(R u65 Z412 65),Z3973,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1336,(R Z2112 u107 107),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4056,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1471,Z2346,Z3321⟩,⟨(R u51 Z902 51),Z1572,(R Z2563 u58 58),Z3629⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3908,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1152 71),(R u6 Z1918 6),Z2784⟩,⟨⟨(R Z471 u76 76),Z3989,(R Z471 u76 76),(R Z471 u76 76)⟩,Z1375,(R Z2168 u122 122),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u71 Z727 71),Z4077,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1493,(R u112 Z2371 112),Z3385⟩,⟨Z973,Z1615,(R Z2593 u122 122),Z3718⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3932 u120 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1229 57),(R u7 Z1967 7),(R u51 Z2811 51)⟩,⟨⟨Z551,Z4013,Z551,Z551⟩,Z1391,Z2239,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u1 Z808 1),Z4101,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1522,(R Z2434 u107 107),Z3509⟩,⟨Z1003,(R u65 Z1684 65),(R u51 Z2656 51),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1063 6),(R (R (R Z1796 u100 100) u107 107) u115 115),Z2722⟩,⟨⟨(R u1 Z376 1),Z3953,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1293 u58 58),(R u57 Z2072 57),(R u57 Z2924 57)⟩,⟨⟨Z633,Z4039,Z633,Z633⟩,Z1451,(R Z2323 u125 125),(R u64 Z3268 64)⟩,⟨⟨Z873,Z4159,Z873,Z873⟩,Z1550,(R u57 Z2506 57),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1113 7),Z1883,Z2757⟩,⟨⟨Z425,Z3977,Z425,Z425⟩,(R Z1346 u59 59),(R Z2138 u58 58),(R (R Z3050 u107 107) u115 115)⟩,⟨⟨Z686,Z4061,Z686,Z686⟩,(R Z1479 u125 125),(R u112 Z2357 112),Z3331⟩,⟨(R u51 Z913 51),Z1578,Z2568,Z3656⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3912,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1158,(R u70 Z1935 70),Z2788⟩,⟨⟨(R u43 Z481 43),Z3997,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1379,(R (R u43 (R Z2194 u35 35) 43) u59 59),(R u57 Z3112 57)⟩,⟨⟨Z735,Z4085,Z735,Z735⟩,Z1508,Z2382,Z3432⟩,⟨Z978,Z1625,(R (R u51 (R Z2618 u35 35) 51) u59 59),Z3724⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3936,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1235 57),(R u71 Z1988 71),(R u51 Z2818 51)⟩,⟨⟨Z590,(R Z4017 u76 76),Z590,Z590⟩,Z1395,Z2276,Z3211⟩,⟨⟨(R u65 Z824 65),(R Z4119 u120 120),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,(R u112 Z2472 112),Z3515⟩,⟨Z1022,(R u36 Z1696 36),Z2660,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),(R u36 (R Z1824 u35 35) 36),Z2736⟩,⟨⟨(R u65 Z396 65),Z3961,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1317 u122 122),(R u57 (R u43 Z2080 43) 57),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z653 6),Z4045,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1456,(R Z2327 u125 125),(R u64 Z3275 64)⟩,⟨⟨Z882,(R Z4163 u120 120),Z882,Z882⟩,Z1563,(R u121 Z2531 121),Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3900,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1129 7),Z1890,Z2761⟩,⟨⟨Z437,Z3981,Z437,Z437⟩,Z1359,(R Z2143 u58 58),Z3086⟩,⟨⟨(R u7 Z704 7),Z4066,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1483,Z2361,Z3339⟩,⟨Z929,Z1583,Z2579,Z3696⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3918,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1191,(R u70 Z1944 70),(R Z2801 u120 120)⟩,⟨⟨(R u43 Z490 43),Z4005,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1383,(R u43 (R u36 Z2225 36) 43),(R u57 Z3122 57)⟩,⟨⟨(R Z763 u48 48),Z4089,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1512,(R Z2406 u48 48),Z3439⟩,⟨Z986,(R Z1638 u128 128),(R u51 Z2648 51),Z3749⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3941,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1251 121),(R u71 Z2000 71),Z2847⟩,⟨⟨(R Z601 u5 5),(R Z4023 u76 76),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1406,Z2297,(R Z3237 u59 59)⟩,⟨⟨(R u65 Z835 65),Z4133,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1532,(R (R u112 Z2484 112) u128 128),Z3531⟩,⟨Z1035,(R u36 Z1707 36),Z2665,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3874,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1095 70),Z1860,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3969,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1321 u122 122),(R u121 Z2098 121),(R u121 Z2938 121)⟩,⟨⟨(R u70 Z668 70),Z4049,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,Z2335,Z3317⟩,⟨⟨Z892,Z4167,Z892,Z892⟩,Z1567,Z2551,Z3610⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z3904 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u71 Z1144 71),(R Z1901 u69 69),Z2766⟩,⟨⟨Z457,Z3985,Z457,Z457⟩,Z1371,Z2161,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u71 Z720 71),(R Z4073 u120 120),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,(R u112 Z2366 112),Z3375⟩,⟨(R Z949 u115 115),Z1587,(R Z2588 u122 122),Z3712⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3926,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1216,(R u70 Z1950 70),(R Z2805 u120 120)⟩,⟨⟨(R (R Z525 u76 76) u107 107),Z4009,(R (R Z525 u76 76) u107 107),(R (R Z525 u76 76) u107 107)⟩,Z1387,(R u43 (R u36 Z2232 36) 43),(R u64 Z3172 64)⟩,⟨⟨(R Z786 u76 76),Z4097,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1517,(R u112 Z2416 112),Z3469⟩,⟨Z999,(R Z1661 u35 35),(R u51 Z2652 51),Z3776⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3945,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1258 121),Z2011,(R (R Z2857 u115 115) u120 120)⟩,⟨⟨Z613,(R Z4029 u76 76),Z613,Z613⟩,Z1414,Z2304,Z3257⟩,⟨⟨Z854,Z4138,Z854,Z854⟩,Z1537,Z2488,Z3566⟩,⟨Z1043,Z1725,(R (R (R Z2694 u100 100) u115 115) u120 120),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1054 u69 69),(R Z1743 u100 100),Z2706⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3950,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1283,Z2064,(R u64 Z2873 64)⟩,⟨⟨Z625,Z4034,Z625,Z625⟩,Z1428,Z2315,(R Z3263 u125 125)⟩,⟨⟨Z866,Z4151,Z866,Z866⟩,Z1545,(R u57 (R u51 Z2502 51) 57),Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3881,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1103 70),Z1879,Z2754⟩,⟨⟨Z417,Z3974,Z417,Z417⟩,Z1339,Z2117,(R u121 Z3026 121)⟩,⟨⟨(R u70 Z677 70),Z4058,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1476 u125 125),Z2348,Z3323⟩,⟨Z903,Z1573,(R Z2565 u58 58),Z3633⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3909,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),(R u6 Z1920 6),Z2785⟩,⟨⟨(R Z473 u76 76),Z3990,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1376,(R Z2169 u122 122),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z729 71),Z4079,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1494,Z2372,Z3386⟩,⟨Z975,Z1616,(R u51 Z2601 51),Z3719⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3933,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1231 57),(R u7 Z1973 7),(R u51 Z2812 51)⟩,⟨⟨Z552,Z4014,Z552,Z552⟩,Z1392,(R u36 Z2243 36),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u1 Z809 1),Z4114,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1523,(R u112 Z2462 112),Z3510⟩,⟨Z1004,Z1687,(R u51 (R u36 Z2657 36) 51),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1065 6),(R (R (R Z1797 u100 100) u107 107) u115 115),Z2727⟩,⟨⟨(R u1 Z382 1),Z3954,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1295 u58 58),(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨(R u6 Z648 6),Z4041,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1453,Z2324,(R u64 Z3269 64)⟩,⟨⟨Z875,Z4160,Z875,Z875⟩,Z1558,(R u121 Z2519 121),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1124 7),Z1884,Z2758⟩,⟨⟨Z431,Z3978,Z431,Z431⟩,(R Z1347 u59 59),(R Z2140 u58 58),Z3052⟩,⟨⟨(R u7 Z694 7),Z4062,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1480 u125 125),(R u112 Z2358 112),Z3333⟩,⟨(R u51 Z916 51),Z1579,Z2570,Z3658⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3913,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1163,(R u70 Z1938 70),Z2796⟩,⟨⟨(R u43 Z484 43),Z3998,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1380,(R (R u43 (R Z2195 u35 35) 43) u59 59),(R u57 Z3116 57)⟩,⟨⟨Z739,(R Z4086 u120 120),Z739,Z739⟩,Z1509,(R u43 Z2393 43),Z3433⟩,⟨Z979,(R Z1635 u128 128),(R (R u51 (R Z2619 u35 35) 51) u59 59),Z3735⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3937,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1237,(R u71 Z1993 71),(R u51 Z2819 51)⟩,⟨⟨Z592,(R Z4018 u76 76),Z592,Z592⟩,Z1402,Z2278,(R u64 Z3219 64)⟩,⟨⟨(R u65 Z826 65),Z4120,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1529,(R u112 Z2474 112),Z3517⟩,⟨(R Z1027 u5 5),Z1701,Z2662,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1089 70),(R u36 Z1825 36),Z2739⟩,⟨⟨(R u65 Z399 65),Z3962,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1318 u122 122),(R u57 Z2081 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u70 Z661 70),Z4046,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,(R Z2328 u125 125),(R u64 Z3277 64)⟩,⟨⟨Z884,(R Z4164 u120 120),Z884,Z884⟩,Z1564,(R u121 Z2532 121),Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1130 7),Z1892,Z2762⟩,⟨⟨Z440,Z3982,Z440,Z440⟩,Z1365,Z2145,Z3087⟩,⟨⟨Z709,Z4068,Z709,Z709⟩,Z1485,Z2362,Z3341⟩,⟨Z935,Z1584,Z2580,Z3707⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3921,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1194,(R u70 Z1946 70),(R Z2802 u120 120)⟩,⟨⟨(R u43 Z493 43),Z4006,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1384,(R u43 Z2226 43),(R u57 Z3123 57)⟩,⟨⟨(R u112 Z769 112),Z4091,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1513,(R u112 Z2410 112),Z3446⟩,⟨Z990,(R Z1639 u128 128),(R u51 Z2649 51),Z3757⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3942,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1252 121),(R u71 Z2003 71),(R (R Z2853 u115 115) u120 120)⟩,⟨⟨Z609,(R Z4025 u76 76),Z609,Z609⟩,Z1408,Z2299,Z3254⟩,⟨⟨Z840,Z4135,Z840,Z840⟩,Z1533,(R (R u112 Z2485 112) u128 128),Z3559⟩,⟨Z1037,Z1710,(R u36 Z2666 36),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3875,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),Z1866,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3970,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1322,(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z670 70),Z4050,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1465,Z2336,Z3318⟩,⟨Z894,Z1569,Z2554,Z3613⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3905,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1146 71),(R Z1902 u69 69),Z2767⟩,⟨⟨Z466,Z3986,Z466,Z466⟩,Z1372,(R Z2164 u122 122),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u71 Z721 71),Z4074,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,(R u112 Z2367 112),Z3380⟩,⟨(R Z950 u115 115),Z1590,(R Z2589 u122 122),Z3713⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3929,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1220 57),(R u70 Z1951 70),Z2806⟩,⟨⟨(R Z526 u107 107),Z4010,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1388,(R u43 Z2233 43),(R Z3183 u58 58)⟩,⟨⟨(R u1 Z798 1),(R Z4098 u120 120),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1518,(R u112 Z2418 112),Z3488⟩,⟨Z1000,(R u65 Z1670 65),(R u51 (R u36 Z2653 36) 51),Z3778⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3946,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1260 121),(R u36 Z2017 36),(R u64 Z2861 64)⟩,⟨⟨Z616,(R Z4030 u76 76),Z616,Z616⟩,Z1416,Z2307,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z856,Z4139,Z856,Z856⟩,Z1538,(R u57 (R u51 Z2490 51) 57),Z3568⟩,⟨Z1045,Z1727,(R (R (R Z2696 u100 100) u115 115) u120 120),Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466241 ok2466241)
