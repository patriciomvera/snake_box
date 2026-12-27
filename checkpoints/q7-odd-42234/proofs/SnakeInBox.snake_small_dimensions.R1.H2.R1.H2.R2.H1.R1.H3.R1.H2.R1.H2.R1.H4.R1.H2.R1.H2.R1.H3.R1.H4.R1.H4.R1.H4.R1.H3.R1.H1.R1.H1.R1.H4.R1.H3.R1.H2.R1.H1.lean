import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2457780 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16712016073) (lf 155653) (lf 155653)) (node (lf 8265006124671624741008) (lf 12483354682) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311931) (lf 14027432137)) (node (node (lf 647175) (lf 8389369917) (lf 647175) (lf 647175)) (node (lf 31338833174565) (lf 126454038577176) (lf 31338833174565) (lf 31338833174565)) (lf 9371810785588483047582) (lf 136903762043081)) (node (node (lf 118208171548823) (lf 3211543) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686309) (lf 139650862661696) (lf 11879686309) (lf 11879686309)) (lf 1026930679425286276) (lf 53332690001999)) (node (node (lf 4093911069) (lf 3342687) (lf 4093911069) (lf 4093911069)) (lf 105015642742935) (lf 58829979639883) (lf 9445746397716005126304))) (node (node (node (lf 73733) (lf 15772237994) (lf 73733) (lf 73733)) (node (lf 1351717) (lf 16643981319) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 6241689621)) (node (node (lf 270353) (lf 140754602934462) (lf 270353) (lf 270353)) (node (lf 128104447402149) (lf 136350717116456) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389105) (lf 423388948615282714)) (node (node (lf 48930482233365) (lf 3162407) (lf 48930482233365) (lf 48930482233365)) (node (lf 11879702695) (lf 138552827412566) (lf 11879702695) (lf 11879702695)) (lf 118210990497987) (lf 123710025195727)) (node (node (lf 8117414157133615939732) (lf 1106053) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023577) (lf 1053955576194228418) (lf 7047258181))) (node (node (node (lf 1630343) (lf 69826438291503) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 12885426193) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356211743) (lf 122610110881943)) (node (node (lf 10134659219) (lf 17248821441) (lf 10134659219) (lf 10134659219)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (lf 9445602264933595545760) (lf 53332555817037)) (node (node (lf 119307817394325) (lf 3211577) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751766697) (lf 128658162139236) (lf 106114751766697) (lf 106114751766697)) (lf 48933166964805) (lf 9371954918371161129118)) (node (node (lf 14966595743) (lf 12885991488) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 14832771277) (lf 468430992672604198))) (node (node (node (lf 630813) (lf 679987) (lf 630813) (lf 630813)) (node (lf 100616656707747) (lf 16643981329) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372719) (lf 66526426882121)) (node (node (lf 1237015) (lf 3195149) (lf 1237015) (lf 1237015)) (node (lf 1053937981860438178) (lf 123157785346106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 111063963566275) (lf 123709890977997)) (node (node (lf 120407194837147) (lf 3162443) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 128106595147913) (lf 123710025179345)) (node (node (lf 53330676293657) (lf 16644087928) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205636634) (lf 14966989007) (lf 57731273269289)))) (node (node (node (node (lf 9518817198302440767492) (lf 7449960547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2885984291) (lf 13422878792) (lf 2885984291) (lf 2885984291)) (lf 68723839311901) (lf 712787)) (node (node (lf 1302673) (lf 16980353213) (lf 1302673) (lf 1302673)) (node (lf 31338833174537) (lf 139648178307096) (lf 31338833174537) (lf 31338833174537)) (lf 35738356162593) (lf 123709622395033)) (node (node (lf 118209782145171) (lf 3195163) (lf 118209782145171) (lf 118209782145171)) (node (lf 1433647) (lf 125357748158536) (lf 1433647) (lf 1433647)) (lf 47833655337027) (lf 69825498701855)) (node (node (lf 6241624093) (lf 3342701) (lf 6241624093) (lf 6241624093)) (lf 101167352037526) (lf 12175328519692063703115) (lf 7181475939))) (node (node (node (lf 1122437) (lf 8389484621) (lf 1122437) (lf 1122437)) (node (lf 10773096719422698307588) (lf 17046683655) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 139101174472861) (lf 50583038361620)) (node (node (lf 1319057) (lf 141304359002337) (lf 1319057) (lf 1319057)) (node (lf 101716705222821) (lf 12483723322) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744817) (lf 122610379350219)) (node (node (lf 3246879172297385738248) (lf 3195179) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 12819226791) (lf 126458467762266) (lf 12819226791) (lf 12819226791)) (lf 127008023060679) (lf 140202833862871)) (node (node (lf 4228128799) (lf 1187973) (lf 4228128799) (lf 4228128799)) (lf 101717107974313) (lf 5167996997) (lf 15638241477))) (node (node (node (lf 79791760533807327459983364) (lf 17248886993) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239321546787) (lf 14362001425) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148527) (lf 122060287959190)) (node (node (lf 1220629) (lf 3195139) (lf 1220629) (lf 1220629)) (node (lf 10994736874783114616866) (lf 119858981978166) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1597507) (lf 8389369947)) (node (node (lf 7969822190145161576596) (lf 3277119) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7084346957107568115856) (lf 128658296356966) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 3246987285079943315464) (lf 53332690051153)) (node (node (lf 12819095703) (lf 14362386518) (lf 12819095703) (lf 12819095703)) (lf 9150418326558640242840) (lf 5436465227) (lf 15571148998))) (node (node (node (lf 1417361) (lf 2039989) (lf 1417361) (lf 1417361)) (node (lf 127005875314855) (lf 17046683665) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117023) (lf 8120967257)) (node (node (lf 47830836387863) (lf 3326221) (lf 47830836387863) (lf 47830836387863)) (node (lf 3020251173) (lf 136351925076026) (lf 3020251173) (lf 3020251173)) (lf 5167947843) (lf 139103053766813)) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (lf 34638307680295) (lf 128106595131529) (lf 123710025113761)) (node (node (lf 106113677910173) (lf 17046741118) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559979) (lf 999913480378728646) (lf 66527500509225)))) (node (node (node (node (lf 1204359) (lf 7181459499) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 15033171975) (lf 6644097059) (lf 6644097059)) (lf 106115557187765) (lf 6107619411)) (node (node (lf 1433735) (lf 8523726942) (lf 1433735) (lf 1433735)) (node (lf 2066251531580122365960) (lf 105564391079976) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292768064666533920) (lf 1117015867454570648)) (node (node (lf 7896026205551422750854) (lf 3211553) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449485359) (lf 138551887888456) (lf 7449485359) (lf 7449485359)) (lf 56630687899719) (lf 69825364451407)) (node (node (lf 12684861595) (lf 3309935) (lf 12684861595) (lf 12684861595)) (lf 35737953558569) (lf 120410282221763) (lf 6913024067))) (node (node (node (lf 1105927) (lf 1639368545190641708) (lf 1105927) (lf 1105927)) (node (lf 125905424130211) (lf 11274616849) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401632412) (lf 52232641470487)) (node (node (lf 1543675923) (lf 17249067233) (lf 1543675923) (lf 1543675923)) (node (lf 128104447385737) (lf 14631207002) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728441) (lf 122060556427466)) (node (node (lf 84122774184073) (lf 3211569) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416605737) (lf 139652607492186) (lf 35737416605737) (lf 35737416605737)) (lf 127008023109831) (lf 122610245099727)) (node (node (lf 6375596059) (lf 11275378728) (lf 6375596059) (lf 6375596059)) (lf 106115288719513) (lf 663629) (lf 127558718357668))) (node (node (node (lf 7379382255801213173892) (lf 17181769936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540153895) (lf 15033171985) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705567) (lf 1777753)) (node (node (lf 10182728842672787832836) (lf 3293443) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102815948431523) (lf 128655075131446) (lf 102815948431523) (lf 102815948431523)) (lf 6644342851) (lf 6510321741)) (node (node (lf 1269787) (lf 3195205) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 136355146301546) (lf 3959840803) (lf 3959840803)) (lf 114912455614661) (lf 436900847076180048)) (node (node (lf 1318945) (lf 15033475168) (lf 1318945) (lf 1318945)) (lf 34638710399027) (lf 5302214727) (lf 127558852591782))) (node (node (node (lf 1417373) (lf 138555109966004) (lf 1417373) (lf 1417373)) (node (lf 127005875364007) (lf 100065759117336) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866543) (lf 8120901657)) (node (node (lf 47832447049751) (lf 3260687) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094042157) (lf 117660629778496) (lf 4094042157) (lf 4094042157)) (lf 6778626117) (lf 1135030266232520860)) (node (node (lf 837756402579759250) (lf 3195229) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913945638) (lf 8560226109437932765320) (lf 123709890961569)) (node (node (lf 123708011454623) (lf 1187975) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637226) (lf 12396576851988690042896) (lf 16712016103)))) (node (node (node (node (lf 1597587) (lf 1925322) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 15435874311) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 6107586579)) (node (node (lf 1695919) (lf 141304358756543) (lf 1695919) (lf 1695919)) (node (lf 3837174995301750308872) (lf 123156577386536) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691421881) (lf 52233044189267)) (node (node (lf 31337759301653) (lf 3178789) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 98530627489893313900199942) (lf 105784551419033653416149022)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (lf 66524279136297) (lf 129206509461699) (lf 1876069))) (node (node (node (lf 581639) (lf 61030076833839) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 12214255633) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244527) (lf 3468384250458863616022)) (node (node (lf 1812127763) (lf 17249050817) (lf 1812127763) (lf 1812127763)) (node (lf 8560081976655523119240) (lf 15704948842) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115288670369) (lf 120960977551514)) (node (node (lf 101715631349911) (lf 3227955) (lf 101715631349911) (lf 101715631349911)) (node (lf 11879702701) (lf 136354475212896) (lf 11879702701) (lf 11879702701)) (lf 8486466157489772093574) (lf 140202699612319)) (node (node (lf 3468267126628559306774) (lf 12214902838) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115288703145) (lf 14027432139) (lf 61029808365607))) (node (node (node (lf 630801) (lf 140753059315888) (lf 630801) (lf 630801)) (node (lf 88858040197222780681601030) (lf 15435874321) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405495) (lf 5973401625)) (node (node (lf 99516339658901) (lf 3211529) (lf 99516339658901) (lf 99516339658901)) (node (lf 129204361715875) (lf 105565599039546) (lf 129204361715875) (lf 129204361715875)) (lf 3615931174303144902723) (lf 68725987057693)) (node (node (lf 10404224882845128286226) (lf 3211591) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416622757) (lf 139654620758136) (lf 12416622757) (lf 12416622757)) (lf 128107132035271) (lf 436899747296051232)) (node (node (lf 53330676293663) (lf 15436128358) (lf 53330676293663) (lf 53330676293663)) (lf 34638576115755) (lf 7449731143) (lf 57731273498697))) (node (node (node (lf 253969) (lf 16712016089) (lf 253969) (lf 253969)) (node (lf 8486322024707362447494) (lf 117657945423896) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7084410014100092207262) (lf 66526426767385)) (node (node (lf 87421443301523) (lf 3195157) (lf 87421443301523) (lf 87421443301523)) (node (lf 499757) (lf 126456722931776) (lf 499757) (lf 499757)) (lf 125907840311491) (lf 53332690034775)) (node (node (lf 1946378261) (lf 3244383) (lf 1946378261) (lf 1946378261)) (lf 279253416822489110) (lf 1663051) (lf 141302345441441)) (node (node (lf 123708011454617) (lf 1474567) (lf 123708011454617) (lf 123708011454617)) (lf 104466155389082) (lf 123709085573321) (lf 16712016101))))) (node (node (node (node (node (lf 286739) (lf 15638012073) (lf 286739) (lf 286739)) (node (lf 8265006124671490523280) (lf 12885426183) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723570860077) (lf 15101206733)) (node (node (lf 385055) (lf 8389361724) (lf 385055) (lf 385055)) (node (lf 22542605918217) (lf 128653061865496) (lf 22542605918217) (lf 22542605918217)) (lf 9371806279240076607646) (lf 119311441666201)) (node (node (lf 118209782161559) (lf 3227927) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685025453) (lf 117661166649416) (lf 12685025453) (lf 12685025453)) (lf 1026932878448541828) (lf 69825498701911)) (node (node (lf 6241394717) (lf 3178861) (lf 6241394717) (lf 6241394717)) (lf 855785096552431766) (lf 58829979607107) (lf 9445746397715736690848))) (node (node (node (lf 172037) (lf 8389484645) (lf 172037) (lf 172037)) (node (lf 24741763391523) (lf 16644104312) (lf 24741763391523) (lf 24741763391523)) (lf 106115557138589) (lf 50583441129540)) (node (node (lf 401425) (lf 140754602934462) (lf 401425) (lf 401425)) (node (lf 101716705222823) (lf 138549740404776) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389089) (lf 423388948615217178)) (node (node (lf 31337759285257) (lf 3227943) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819243183) (lf 139652339056726) (lf 12819243183) (lf 12819243183)) (lf 127007083520195) (lf 140202833862875)) (node (node (lf 1302559) (lf 139269) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 1053962173398221003) (lf 7047258149))) (node (node (node (lf 1122313) (lf 13503516619794991923246) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 12886089792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956087) (lf 122609976533143)) (node (node (lf 10403094675) (lf 9482770506747171569856) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 105565330604086) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595480224) (lf 68725987057755)) (node (node (lf 119309428007061) (lf 3309881) (lf 119309428007061) (lf 119309428007061)) (node (lf 11879686313) (lf 136354743648356) (lf 11879686313) (lf 11879686313)) (lf 57729796874311) (lf 9371954918370892693662)) (node (node (lf 10671579287) (lf 13422362629) (lf 10671579287) (lf 10671579287)) (lf 136902151184537) (lf 14832738501) (lf 495453140528185382))) (node (node (node (lf 630829) (lf 6577340466) (lf 630829) (lf 630829)) (node (lf 127004935774371) (lf 16644186232) (lf 127004935774371) (lf 127004935774371)) (lf 106115691372703) (lf 48934106505241)) (node (node (lf 30238247673875) (lf 3244301) (lf 30238247673875) (lf 30238247673875)) (node (lf 1053944579064430763) (lf 125356808634426) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 139103322218715)) (node (node (lf 102814874558611) (lf 3195211) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 119311039013061) (lf 141302345490649)) (node (node (lf 87045020344130017658339344) (lf 16912449541) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279256166205571098) (lf 13893198023) (lf 66527500738633)))) (node (node (node (node (lf 1204357) (lf 7449960523) (lf 1204357) (lf 1204357)) (node (lf 3422855203) (lf 14362001415) (lf 3422855203) (lf 3422855203)) (lf 11658630518499585654812) (lf 745555)) (node (node (lf 1433745) (lf 140754468700348) (lf 1433745) (lf 1433745)) (node (lf 26940786647049) (lf 12080971816) (lf 26940786647049) (lf 26940786647049)) (lf 35738222010401) (lf 136904298930329)) (node (node (lf 118209782210711) (lf 3244315) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288719403) (lf 126457259802696) (lf 3288719403) (lf 3288719403)) (lf 56629748359235) (lf 52232909938767)) (node (node (lf 3394471143134332141588) (lf 3162479) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 855785096552431766) (lf 113813212455107) (lf 6778806339))) (node (node (node (lf 1220741) (lf 8389484589) (lf 1220741) (lf 1220741)) (node (lf 10773348923200854310916) (lf 17046757502) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 7084401006900703232156) (lf 50583441014804)) (node (node (lf 1450129) (lf 141304359002305) (lf 1450129) (lf 1450129)) (node (lf 97318121808009) (lf 12886376512) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744801) (lf 122610379350171)) (node (node (lf 3246879176145877778440) (lf 3260715) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 855780697969082534) (lf 128657491050586) (lf 855780697969082534) (lf 855780697969082534)) (lf 118211393151171) (lf 123710025162911)) (node (node (lf 6375612447) (lf 10200743941) (lf 6375612447) (lf 6375612447)) (lf 101717107974297) (lf 630859) (lf 15638241445))) (node (node (node (lf 79791760605864921497911300) (lf 17248886961) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56627600613411) (lf 14362484822) (lf 56627600613411) (lf 56627600613411)) (lf 34638576148511) (lf 118761685827734)) (node (node (lf 1677893651) (lf 3219847) (lf 1677893651) (lf 1677893651)) (node (lf 10994736881380318609451) (lf 123157516910646) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 4765294659) (lf 6241869853)) (node (node (lf 7969822186296669536392) (lf 3309887) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959873587) (lf 136354877866086) (lf 3959873587) (lf 3959873587)) (lf 3837319124235667931144) (lf 53332690051105)) (node (node (lf 14966579351) (lf 14630469637) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433495704) (lf 5436465223) (lf 15571148966))) (node (node (node (lf 1679505) (lf 2072805) (lf 1679505) (lf 1679505)) (node (lf 100617059360931) (lf 17046839422) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 6510288921)) (node (node (lf 47832447000599) (lf 3162383) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009387) (lf 138550948364346) (lf 4094009387) (lf 4094009387)) (lf 6778560579) (lf 139103322218701)) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (lf 34638307680279) (lf 128107668971721) (lf 141302345490593)) (node (node (lf 123705863954589) (lf 139271) (lf 123705863954589) (lf 123705863954589)) (lf 105016045559963) (lf 1712209) (lf 15638257893)))) (node (node (node (node (lf 1335431) (lf 7181262891) (lf 1335431) (lf 1335431)) (node (lf 3422904355) (lf 15033491552) (lf 3422904355) (lf 3422904355)) (lf 106115557187757) (lf 5839151171)) (node (node (lf 1695879) (lf 8523726910) (lf 1695879) (lf 1695879)) (node (lf 3837174995301750325284) (lf 109962437656616) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064666468384) (lf 1117012018962432152)) (node (node (lf 1253401) (lf 3277089) (lf 1253401) (lf 1253401)) (node (lf 3154468903) (lf 139651399532616) (lf 3154468903) (lf 3154468903)) (lf 56630151012419) (lf 69825364451359)) (node (node (lf 14832345243) (lf 3342703) (lf 14832345243) (lf 14832345243)) (lf 35737953558553) (lf 129206375243971) (lf 6913024035))) (node (node (node (lf 73735) (lf 1639378441197944876) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 11275477032) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 47834326425623)) (node (node (lf 1812111379) (lf 17249067201) (lf 1812111379) (lf 1812111379)) (node (lf 128105521225897) (lf 15033860192) (lf 128105521225897) (lf 128105521225897)) (lf 106115557105825) (lf 999920078253801626)) (node (node (lf 101715094462613) (lf 3309873) (lf 101715094462613) (lf 101715094462613)) (node (lf 11215841098488869093392) (lf 125359358771296) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7896134315035445444742) (lf 140202699612375)) (node (node (lf 4228112407) (lf 1474565) (lf 4228112407) (lf 4228112407)) (lf 136902151184567) (lf 6241755205) (lf 1892455))) (node (node (node (lf 7379454313395251101828) (lf 17181769904) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 30239724199971) (lf 15033573472) (lf 30239724199971) (lf 30239724199971)) (lf 69823216672815) (lf 6510288983)) (node (node (lf 86321931657363) (lf 3326211) (lf 86321931657363) (lf 86321931657363)) (node (lf 129204227498147) (lf 136351656640566) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 8389402717)) (node (node (lf 50031738724379) (lf 3227973) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840787) (lf 138554169589866) (lf 3959840787) (lf 3959840787)) (lf 119310502125765) (lf 436900847076180000)) (node (node (lf 35736342749213) (lf 15301640197) (lf 35736342749213) (lf 35736342749213)) (lf 34638710399019) (lf 6375989323) (lf 15503769766))) (node (node (node (lf 1679517) (lf 2039929) (lf 1679517) (lf 1679517)) (node (lf 6715398561535624495238) (lf 102264782405656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866527) (lf 66526963769417)) (node (node (lf 84022336846697872777953286) (lf 3293455) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 401453) (lf 119859653066816) (lf 401453) (lf 401453)) (lf 97926681079912863791333380) (lf 1135028616763637916)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945622) (lf 8560262138234951729288) (lf 141302345474257)) (node (node (lf 106113677893785) (lf 10201653272) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637210) (lf 12396644407632502292496) (lf 15638257865)))) (node (node (node (node (lf 1597603) (lf 1925290) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 15436144742) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 6241804357)) (node (node (lf 927837191354318982) (lf 17181958366) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121824421) (lf 125355600674856) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421873) (lf 52233044189259)) (node (node (lf 18143619768329) (lf 3195173) (lf 18143619768329) (lf 18143619768329)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (lf 98531217785703672605851654) (lf 105785658228184424664121374)) (node (node (lf 12684861589) (lf 57349) (lf 12684861589) (lf 12684861589)) (lf 66524279136281) (lf 129207314800843) (lf 7047258211))) (node (node (node (lf 1122439) (lf 69826438324303) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 12215001142) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244511) (lf 423386749323591702)) (node (node (lf 3422740499) (lf 141304224555201) (lf 3422740499) (lf 3422740499)) (node (lf 8560118005452542083208) (lf 16644472952) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197695665) (lf 122060489179290)) (node (node (lf 119307817394327) (lf 3277107) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751783081) (lf 138553498501216) (lf 106114751783081) (lf 106114751783081)) (lf 8486466157489704943750) (lf 140202699579599)) (node (node (lf 10805829787) (lf 12482723845) (lf 10805829787) (lf 10805829787)) (lf 106115288703129) (lf 13758980293) (lf 61029808136231))) (node (node (node (lf 237573) (lf 140753059315888) (lf 237573) (lf 237573)) (node (lf 88859811084653856798556166) (lf 15436226662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405487) (lf 53332287348809)) (node (node (lf 702645114753925252) (lf 3227913) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 129205167055019) (lf 109963645616186) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 8389369933)) (node (node (lf 10404368998033204142098) (lf 3227975) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (lf 114912455614601) (lf 123710025212121)) (node (node (lf 35736342732825) (lf 15704342533) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115739) (lf 7449862223) (lf 57731273498665))) (node (node (node (lf 385041) (lf 16712016057) (lf 385041) (lf 385041)) (node (lf 8486322024707295297670) (lf 119856968712216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751548590) (lf 123709622509769)) (node (node (lf 100615582834835) (lf 3227925) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686315) (lf 128655746220096) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 53332690034767)) (node (node (lf 4093878299) (lf 3277151) (lf 4093878299) (lf 4093878299)) (lf 105015777091751) (lf 50032947060803) (lf 9445746397716005191888)) (node (node (lf 7084274890716363292816) (lf 1474695) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1548349) (lf 14027448521) (lf 15638241481))))) (node (node (node (node (node (lf 548883) (lf 9150634525732254580904) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 12886007872) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 15101206729)) (node (node (lf 647199) (lf 17249050845) (lf 647199) (lf 647199)) (node (lf 26940786663433) (lf 136349643374616) (lf 26940786663433) (lf 26940786663433)) (lf 1581121) (lf 136903762043033)) (node (node (lf 100615985488019) (lf 3277079) (lf 100615985488019) (lf 100615985488019)) (node (lf 12684992677) (lf 119860189937736) (lf 12684992677) (lf 12684992677)) (lf 1026932878649892996) (lf 53332690001951)) (node (node (lf 4093878293) (lf 3195245) (lf 4093878293) (lf 4093878293)) (lf 104465954168998) (lf 12175256455500821782594) (lf 9445746396616225063072))) (node (node (node (lf 303109) (lf 7181475917) (lf 303109) (lf 303109)) (node (lf 55528088969251) (lf 16912449543) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472885) (lf 50583441129492)) (node (node (lf 663569) (lf 17114579134) (lf 663569) (lf 663569)) (node (lf 97318121824393) (lf 139649252048936) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744825) (lf 414381199000682522)) (node (node (lf 2066179465188917542920) (lf 3309863) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 11745452199) (lf 123159932829786) (lf 11745452199) (lf 11745452199)) (lf 118211393167559) (lf 123710025195679)) (node (node (lf 2214846491) (lf 1187845) (lf 2214846491) (lf 2214846491)) (lf 11511056563710617518104) (lf 1053962173263995074) (lf 6778560549))) (node (node (node (lf 40134926082057) (lf 13503584176538449985582) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113757855876) (lf 13422362641) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823350956079) (lf 122060287959238)) (node (node (lf 10403111059) (lf 3162371) (lf 10403111059) (lf 10403111059)) (node (lf 58827831861283) (lf 109963377180726) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933327044768) (lf 53332555816989)) (node (node (lf 6789122479188201341064) (lf 3178813) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953460909) (lf 138553766936676) (lf 12953460909) (lf 12953460909)) (lf 44535120453641) (lf 9371950412022486253726)) (node (node (lf 12819095707) (lf 13422862408) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594024) (lf 990906280989769924) (lf 495452590436827174))) (node (node (node (lf 9887797121271134814212) (lf 2072825) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059377319) (lf 16912449553) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117047) (lf 66526426882073)) (node (node (lf 47830433718291) (lf 3260685) (lf 47830433718291) (lf 47830433718291)) (node (lf 1417261) (lf 126456320278586) (lf 1417261) (lf 1417261)) (lf 4899512387) (lf 123709890977949)) (node (node (lf 120407060603027) (lf 3244363) (lf 120407060603027) (lf 120407060603027)) (lf 34638441930791) (lf 128107132035269) (lf 123710025179297)) (node (node (lf 87046200935750735069642768) (lf 16912523388) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 270248416591036442) (lf 14966972619) (lf 66527500738601)))) (node (node (node (node (lf 1335429) (lf 7449960491) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 14362402902) (lf 2886000675) (lf 2886000675)) (lf 11658900734477227884572) (lf 680003)) (node (node (lf 1695889) (lf 2089087) (lf 1695889) (lf 1695889)) (node (lf 31338833158153) (lf 100066832859176) (lf 31338833158153) (lf 31338833158153)) (lf 35738221944865) (lf 136903761928345)) (node (node (lf 6715326495144419672198) (lf 3277083) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3288719399) (lf 128656283091016) (lf 3288719399) (lf 3288719399)) (lf 47834058006599) (lf 69825364451415)) (node (node (lf 10805813403) (lf 3211631) (lf 10805813403) (lf 10805813403)) (lf 104465886920854) (lf 120410416455883) (lf 6778806307))) (node (node (node (lf 1351813) (lf 8389435469) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 10200743953) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697964) (lf 1761367)) (node (node (lf 1712273) (lf 17249067257) (lf 1712273) (lf 1712273)) (node (lf 128104984289445) (lf 13423247432) (lf 128104984289445) (lf 128104984289445)) (lf 106115557171377) (lf 121510733373595)) (node (node (lf 3246879176145877762056) (lf 3309867) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 1450033) (lf 136354072559706) (lf 1450033) (lf 1450033)) (lf 127007486173379) (lf 140202833862863)) (node (node (lf 2080595991) (lf 10201636888) (lf 2080595991) (lf 2080595991)) (lf 136901614297269) (lf 5436448837) (lf 128108474179749))) (node (node (node (lf 110512261243017) (lf 15638077617) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239724216359) (lf 14630469649) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705591) (lf 999917878962077846)) (node (node (lf 1946329107) (lf 3227907) (lf 1946329107) (lf 1946329107)) (node (lf 102816082665643) (lf 125356540198966) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 68725718605901)) (node (node (lf 7969822190145161576584) (lf 3350935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405347) (lf 138553901154406) (lf 3691405347) (lf 3691405347)) (lf 3837319128084159971336) (lf 53332689952801)) (node (node (lf 14966841503) (lf 14630821978) (lf 14966841503) (lf 14966841503)) (lf 9150449853405299277976) (lf 6376005711) (lf 127558852591782))) (node (node (node (lf 1286277) (lf 2072757) (lf 1286277) (lf 1286277)) (node (lf 127005338427555) (lf 92369177608216) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309471) (lf 8120901705)) (node (node (lf 30238650327059) (lf 3211535) (lf 30238650327059) (lf 30238650327059)) (node (lf 368683) (lf 139650460008506) (lf 368683) (lf 368683)) (lf 5167980613) (lf 139103322218653)) (node (node (lf 120409073901723) (lf 3244369) (lf 120409073901723) (lf 120409073901723)) (lf 30239992635415) (lf 8560262142083443769540) (lf 123709890961617)) (node (node (lf 106113677910169) (lf 1187847) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 53331750412361) (lf 128108608659657)))) (node (node (node (node (lf 1597575) (lf 61030076801067) (lf 1597575) (lf 1597575)) (node (lf 6644129827) (lf 15301640199) (lf 6644129827) (lf 6644129827)) (lf 106115557187741) (lf 5839151123)) (node (node (lf 1433759) (lf 8523595838) (lf 1433759) (lf 1433759)) (node (lf 3837174991453258285064) (lf 117659019165736) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064398032928) (lf 1117015867454455960)) (node (node (lf 18143619768341) (lf 3293473) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228243499) (lf 119861129461846) (lf 4228243499) (lf 4228243499)) (lf 56630687883331) (lf 69825364418639)) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (lf 66524816023607) (lf 129207314784459) (lf 7181459523))) (node (node (node (lf 188423) (lf 69826438324327) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 1474577) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 52232641372183)) (node (node (lf 3422724115) (lf 141304358772929) (lf 3422724115) (lf 3422724115)) (node (lf 6789194545579406164104) (lf 15302295652) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 122060556427418)) (node (node (lf 119307280507029) (lf 3162419) (lf 119307280507029) (lf 119307280507029)) (node (lf 11215908654132681342992) (lf 126458870415456) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8486430125394151096454) (lf 122610245099679)) (node (node (lf 6375596055) (lf 1474693) (lf 6375596055) (lf 6375596055)) (lf 101717107875993) (lf 630853) (lf 61029942616103))) (node (node (node (lf 237585) (lf 15570960560) (lf 237585) (lf 237585)) (node (lf 56628540137507) (lf 15301640209) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672799) (lf 5973401673)) (node (node (lf 99516071190675) (lf 3350935) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167038635) (lf 138550679928886) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 6510321693)) (node (node (lf 50031738740763) (lf 3342661) (lf 50031738740763) (lf 50031738740763)) (node (lf 11289668611578869858322) (lf 139653681234026) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 128106595147973) (lf 436900847076114464)) (node (node (lf 35736342749209) (lf 15301910628) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399003) (lf 7449731147) (lf 1908841))) (node (node (node (lf 1679533) (lf 17249018073) (lf 1679533) (lf 1679533)) (node (lf 8486285992611741450374) (lf 105563317338136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833775) (lf 53332287234073)) (node (node (lf 84023517438318590189256710) (lf 3326223) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094009381) (lf 123158187999296) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 1135030266232406172)) (node (node (lf 1286173) (lf 3162463) (lf 1286173) (lf 1286173)) (lf 252231819058266134) (lf 8560262142083443769480) (lf 123709890896033)) (node (node (lf 123705863938201) (lf 11274616839) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844155546) (lf 114912858317001) (lf 15638257833)))) (node (node (node (node (lf 873787397950718084) (lf 15772237994) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 15704342535) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 6241804309)) (node (node (lf 1187857) (lf 17181958334) (lf 1187857) (lf 1187857)) (node (lf 101716168335525) (lf 126455112319016) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421857) (lf 52233044189211)) (node (node (lf 48930482233367) (lf 3227941) (lf 48930482233367) (lf 48930482233367)) (node (lf 7449600047) (lf 128657222615126) (lf 7449600047) (lf 7449600047)) (lf 98531217821735768159698950) (lf 105785658223678075989245982)) (node (node (lf 14832345237) (lf 1105925) (lf 14832345237) (lf 14832345237)) (lf 35737953443865) (lf 129207314768067) (lf 6778806341))) (node (node (node (lf 1237127) (lf 69826438324271) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 12482723857) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956091) (lf 396364601467912214)) (node (node (lf 5570224147) (lf 17249018081) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034123400) (lf 16912908412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 1810525)) (node (node (lf 119309428007063) (lf 3309875) (lf 119309428007063) (lf 119309428007063)) (node (lf 11879702697) (lf 139653010145376) (lf 11879702697) (lf 11879702697)) (lf 1646665) (lf 140202699579551)) (node (node (lf 10805829783) (lf 12483338298) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 14832738507) (lf 495453140528414790))) (node (node (node (lf 630789) (lf 811091) (lf 630789) (lf 630789)) (node (lf 88859811120685952352403462) (lf 15704342545) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691405471) (lf 66526963769431)) (node (node (lf 810733704834072708) (lf 3326217) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 129205167022243) (lf 117660227125306) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 8389369885)) (node (node (lf 10404369013426366930962) (lf 3260743) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12685058197) (lf 128107668906183) (lf 123710025212113)) (node (node (lf 53328528777241) (lf 15704563818) (lf 53328528777241) (lf 53328528777241)) (lf 2287666513556575436826) (lf 14027448523) (lf 66527500755017))) (node (node (node (lf 647185) (lf 1153058409375531192) (lf 647185) (lf 647185)) (node (lf 1384489) (lf 123155503644696) (lf 1384489) (lf 1384489)) (lf 9371810785588751548574) (lf 136904298930391)) (node (node (lf 118207768879251) (lf 3277077) (lf 118207768879251) (lf 118207768879251)) (node (lf 11611234469) (lf 136352327729216) (lf 11611234469) (lf 11611234469)) (lf 918844288368394372) (lf 69825498701915)) (node (node (lf 6241361947) (lf 3293535) (lf 6241361947) (lf 6241361947)) (lf 105015777091735) (lf 58829979623499) (lf 8302034753247350751392)) (node (node (lf 8264866511433774596240) (lf 12214919222) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026797) (lf 15101206735) (lf 15638241449))))) (node (node (node (node (node (lf 548899) (lf 1925227) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 13422362631) (lf 2617548835) (lf 2617548835)) (lf 68723839311917) (lf 8265082710607389065360)) (node (node (lf 9961593105864873607174) (lf 17249050813) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727649128487) (lf 138548666662936) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260897) (lf 136904298930377)) (node (node (lf 118208171532435) (lf 3162395) (lf 118208171532435) (lf 118208171532435)) (node (lf 846773498580123812) (lf 123158724870216) (lf 846773498580123812) (lf 846773498580123812)) (lf 1630279) (lf 69825498701903)) (node (node (lf 6241361941) (lf 3309933) (lf 6241361941) (lf 6241361941)) (lf 104465954168982) (lf 12175328513094859710530) (lf 6913040483))) (node (node (node (lf 565253) (lf 7181475885) (lf 565253) (lf 565253)) (node (lf 55528357437477) (lf 16912539772) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472877) (lf 48384015106068)) (node (node (lf 1187977) (lf 17249067261) (lf 1187977) (lf 1187977)) (node (lf 128105521160359) (lf 12215287862) (lf 128105521160359) (lf 128105521160359)) (lf 106115691323553) (lf 423388398255423514)) (node (node (lf 3246879176145877778452) (lf 3162411) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 12819226795) (lf 125358956118106) (lf 12819226795) (lf 12819226795)) (lf 127007486189767) (lf 123710025162959)) (node (node (lf 2214846487) (lf 1089553) (lf 2214846487) (lf 2214846487)) (lf 106115288719541) (lf 1679437) (lf 468429893160960036))) (node (node (node (lf 79790579942186610048679940) (lf 13503584176538181550126) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 13422960712) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 999917878962077846)) (node (node (lf 84672462880915) (lf 3187075) (lf 84672462880915) (lf 84672462880915)) (node (lf 10994520702001000833058) (lf 117659958689846) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602263833815416992) (lf 6241869901)) (node (node (lf 7969714099905612644488) (lf 3277117) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953460905) (lf 139653278580836) (lf 12953460905) (lf 12953460905)) (lf 3837319128084159971396) (lf 1843297)) (node (node (lf 14966579355) (lf 14362001413) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433594008) (lf 1695823) (lf 128108608413863))) (node (node (node (lf 1286289) (lf 2040037) (lf 1286289) (lf 1286289)) (node (lf 127005338443943) (lf 16912621692) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117039) (lf 6510288969)) (node (node (lf 30238650343447) (lf 3293453) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288703019) (lf 128655343566906) (lf 3288703019) (lf 3288703019)) (lf 55530236715075) (lf 139103053766861)) (node (node (lf 120409073885339) (lf 3342667) (lf 120409073885339) (lf 120409073885339)) (lf 34638441930775) (lf 128107668906181) (lf 141302345490641)) (node (node (lf 87046201075363972919820304) (lf 17046683653) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 279255615845777434) (lf 14966972615) (lf 57731139051561)))) (node (node (node (node (lf 1597573) (lf 7181459531) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 14630838362) (lf 3422871587) (lf 3422871587)) (lf 11658900736126696652828) (lf 679955)) (node (node (lf 1302663) (lf 69826438225983) (lf 1302663) (lf 1302663)) (node (lf 57727649128457) (lf 102265856147496) (lf 57727649128457) (lf 57727649128457)) (lf 292768064666533936) (lf 1117015867454570696)) (node (node (lf 7895918115861830975622) (lf 3178785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228259887) (lf 136352864600136) (lf 4228259887) (lf 4228259887)) (lf 56630151028807) (lf 52232909938719)) (node (node (lf 10537361557) (lf 3285391) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 129206509478091) (lf 7181492323))) (node (node (node (lf 1613957) (lf 8389435437) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 10201735192) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697948) (lf 52232641470535)) (node (node (lf 1204243) (lf 141304358969569) (lf 1204243) (lf 1204243)) (node (lf 128105521160357) (lf 14362771542) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171361) (lf 122610245001371)) (node (node (lf 88520954929301) (lf 3178801) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416622121) (lf 138553095848026) (lf 35737416622121) (lf 35737416622121)) (lf 127008023044291) (lf 140202833862815)) (node (node (lf 4228112411) (lf 11274616837) (lf 4228112411) (lf 4228112411)) (lf 106115288719529) (lf 6241787981) (lf 15369543845))) (node (node (node (lf 6198790635083801870468) (lf 17248690353) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003282983) (lf 14630920282) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 122060220711062)) (node (node (lf 1946361877) (lf 3260675) (lf 1946361877) (lf 1946361877)) (node (lf 129204361732267) (lf 126456051843126) (lf 129204361732267) (lf 129204361732267)) (lf 5570601027) (lf 68725718605853)) (node (node (lf 7969822190145161560200) (lf 3178821) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3691405331) (lf 139653412798566) (lf 3691405331) (lf 3691405331)) (lf 3837319128084159954952) (lf 53332555735073)) (node (node (lf 8191210140627843104918) (lf 15033171973) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 7449747535) (lf 127558852591782))) (node (node (node (lf 1417349) (lf 1876149) (lf 1417349) (lf 1417349)) (node (lf 127005875298467) (lf 12080840728) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866551) (lf 5973286937)) (node (node (lf 47832446984211) (lf 3244303) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288703013) (lf 109964048269376) (lf 3288703013) (lf 3288703013)) (lf 6778593349) (lf 1135030266232520908)) (node (node (lf 120409073868947) (lf 3342673) (lf 120409073868947) (lf 120409073868947)) (lf 34638307581975) (lf 7969930299079227113608) (lf 141302345474265)) (node (node (lf 123705863954585) (lf 1105937) (lf 123705863954585) (lf 123705863954585)) (lf 105015911211163) (lf 53331750395977) (lf 128108608659625)))) (node (node (node (node (lf 1335443) (lf 495454789460115498) (lf 1335443) (lf 1335443)) (node (lf 3615787041520735256611) (lf 15301927012) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139101174472891) (lf 6107586627)) (node (node (lf 1695903) (lf 69826371108926) (lf 1695903) (lf 1695903)) (node (lf 3837174995301750325256) (lf 119858042454056) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292766964886405152) (lf 1794139)) (node (node (lf 13745439023113) (lf 3326241) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449468971) (lf 123159664394326) (lf 7449468971) (lf 7449468971)) (lf 56630687948871) (lf 69825364418591)) (node (node (lf 12684894365) (lf 3187075) (lf 12684894365) (lf 12684894365)) (lf 31339772715033) (lf 120410416439491) (lf 7181459491))) (node (node (node (lf 319495) (lf 61030076833871) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 1474705) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244535) (lf 423386749323591750)) (node (node (lf 5570207763) (lf 17249050849) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034123428) (lf 15436513382) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728417) (lf 999920078253801626)) (node (node (lf 88520954929289) (lf 3195187) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783085) (lf 128657893703776) (lf 106114751783085) (lf 106114751783085)) (lf 8486466154191170060422) (lf 140202699612367)) (node (node (lf 6375858207) (lf 12214255621) (lf 6375858207) (lf 6375858207)) (lf 136901614297257) (lf 761933) (lf 61029808365639))) (node (node (node (lf 368657) (lf 17181573296) (lf 368657) (lf 368657)) (node (lf 56628540203047) (lf 15302008932) (lf 56628540203047) (lf 56628540203047)) (lf 96111964126363120197550110) (lf 8120901719)) (node (node (lf 99516339626131) (lf 3178761) (lf 99516339626131) (lf 99516339626131)) (node (lf 102816082649251) (lf 139650191573046) (lf 102816082649251) (lf 102816082649251)) (lf 5570650179) (lf 68725987057741)) (node (node (lf 50031738707987) (lf 3162439) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685090997) (lf 138555109113976) (lf 12685090997) (lf 12685090997)) (lf 119311039013063) (lf 436900846807679008)) (node (node (lf 53328528793625) (lf 15435874309) (lf 53328528793625) (lf 53328528793625)) (lf 33539064487963) (lf 6375989319) (lf 66527500755045))) (node (node (node (lf 918828892453732484) (lf 17249018041) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486322021408760414342) (lf 109961363914776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551833759) (lf 66526963769369)) (node (node (lf 84023517546408279781031942) (lf 3178773) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 368677) (lf 125357211287616) (lf 368677) (lf 368677)) (lf 125907571876035) (lf 1826911)) (node (node (lf 2214830107) (lf 3211615) (lf 2214830107) (lf 2214830107)) (lf 279253966913847318) (lf 8560262142083443753096) (lf 123709622460577)) (node (node (lf 123708011454621) (lf 11275395112) (lf 123708011454621) (lf 123708011454621)) (lf 103366643761306) (lf 14027448525) (lf 128108608430249)))) (node (node (node (node (lf 1089541) (lf 15772237994) (lf 1089541) (lf 1089541)) (node (lf 93469629776035) (lf 15704580202) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021021) (lf 5570600981)) (node (node (lf 139273) (lf 140754602934462) (lf 139273) (lf 139273)) (node (lf 92919941079177) (lf 128654135607336) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744829) (lf 423388948615282762)) (node (node (lf 18143619751945) (lf 3309861) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702699) (lf 136353804124246) (lf 11879702699) (lf 11879702699)) (lf 113812943986883) (lf 123710025195735)) (node (node (lf 14832607389) (lf 1089543) (lf 14832607389) (lf 14832607389)) (lf 66524816023593) (lf 981897982156300482) (lf 6778806309))) (node (node (node (lf 1368199) (lf 69826438291535) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 12483436602) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356211759) (lf 423386749323493398)) (node (node (lf 3422773267) (lf 17249018049) (lf 3422773267) (lf 3422773267)) (node (lf 8560118009301034107016) (lf 17047126142) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545776) (lf 6510321755)) (node (node (lf 88520954912905) (lf 3178809) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953460911) (lf 126459138850916) (lf 12953460911) (lf 12953460911)) (lf 44535120453701) (lf 8265145767599913156766)) (node (node (lf 12819112095) (lf 12885426181) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 14027432133) (lf 495453140528414758))) (node (node (node (lf 368669) (lf 811059) (lf 368669) (lf 368669)) (node (lf 96218610196643) (lf 15704662122) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117051) (lf 53332287348761)) (node (node (lf 810733705035423876) (lf 3178765) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 837765199746654370) (lf 119859250413626) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 105181121531399715726917660)) (node (node (lf 102815008792731) (lf 3342663) (lf 102815008792731) (lf 102815008792731)) (lf 12148056213) (lf 119310502125705) (lf 141302345490653)) (node (node (lf 53330676293661) (lf 16643981317) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205636650) (lf 14027448519) (lf 66527500754985))) (node (node (node (lf 385031) (lf 2072701) (lf 385031) (lf 385031)) (node (lf 26940786663461) (lf 125354526933016) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751483038) (lf 123709622509721)) (node (node (lf 100615985504407) (lf 3162391) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992683) (lf 138551351017536) (lf 12684992683) (lf 12684992683)) (lf 8412634141899923931268) (lf 53332690034719)) (node (node (lf 2214830101) (lf 3318163) (lf 2214830101) (lf 2214830101)) (lf 101717107859607) (lf 50033081278531) (lf 9445746397716005191840)) (node (node (lf 8265006124671624773776) (lf 12482723847) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026781) (lf 123709085556937) (lf 128108474212521))))))
set_option maxRecDepth 524288 in
private def p2457780 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32be4378a36995b021c42188f312fe26424b0c99712c110be26e85bb0a0510b62178071085932ae301885a99530ebc653c26905792fce2148bf2994b09b43e54ca3875e0e12650c5310f91327e2e184fc993b14bc3e44c9b8b86140a64cc0450259325e35d86b10c9e03143748170992b19242ab864e97331ba45cc4c9388ce228a648c465113d323e1e081f90299323634487829917149c3e44c898e4e1dea643c7f30f95321637b829099070d1c25f4c81938e31fe6168c798cae305263bc25f057531d6292864a98e709841c44c718e4e14943264bcd979a26ca62cc7f510a9310e12387d2987b09bc1c44c378df21d4a5f5c5070fa52f365e6865110da278c5f58651000226ac33f8c7897fb11346284bf598b2276a5f4c31109292f3643689e3179a2fa45f5cc15138d2fa60708c3d18f12f3661680e1004e008c3348657139e271c61d89cb0c161b24314499b8886224a4a4c2470711152638182918886225202ec08708ae23c44c7894880b714443de400198e22f344ef8291136e01744df80e113660e9c1c48001074626bc13489d717d22faa000c291136e01744df80e113662ffc23289e7086a30dc02d89a300460084000899b112a04b40da8c7701ee079c47f8997121d017602e8bcd13be0e844e38c3701c2009c0118021025a07440f089cf0c5630f45e786bd0cf6272c4e1871f18e501765e689df074230dc011802100ba279c09681e11162273a02ecbcd13be0e8414889c7186e038402e89a3004e008c0108001133604b40d381e101ee273c47f88c712d230f433d87631386193c28385490be62f2e2e68c428523038461b8bcd13be26cc5fe829113ce2f2c1cd89c70046008409681d118162fd44e74bf98772306a5fac729004e008c0108c74852326cc5fe829092eb0ee45fc42918042008c5e689df073630dc07080e717ea26fc09681d100b6268c1488893112a176c63b81e7121e231c4ba8bcf0e310a460128021086a0dbc22689bb0822130c260832d07720a4263ec99712e92fd61cd89c7004e008c010812d03a207844e78bf513ce1ca463acc3d0cf618ac4e186bd18e7193c3c085070bd615225fac02100460e6c09681e117ea21845e78c7297fb26cc4e38c75179626fc61b8bfd13ce22d463ccc0b139d306619d84bc9817009c0118c0a97fb26cc4df8bfd1182273a5fec02100462f344ef839b186e04b40e8802518ee225421a836f089a26ec2088c7b135e2ff414a8c79183131ee1dc8347097931e6012802117fa0a544eb87e90a52270a63bc02700461d2c3154c75979a039c61b89df0736009c0118021025a07844e78627179e218463988b113cd31ce4d1899b0886224c44a83710bb61c6418d88f59302235604388d511e931c661b8c1498df05bc35d4c6d8dee193a635c6f717d931a60b783f8986f2f3461b4c67907e2242632c5290c95318e2328bfe98c31e1c4314c5f8f0e1ef262ec51118b71e1c3e04c599046274a62bc459070d315613487ca98a711bc1f94c518e062252627c73b1135313629487c8989721044494c4984d22fc2623c3290135311638387571887173c4484c418dee224261fc67b0c9130f65e789cb18771c7c3244c398c0a200c42d4c378ce2277a616cc2d136530d6294864c98670fec1f94c31906a1f12617c34b06e1241e4cb8906985b21a44ef4c2b839a1202614c67d0c91309e44a85db11253096394889e921326644844c2385be206a610c637183f17644484c1d8e1a225260dc347098930663ea87c913ad0a4614889ae982b009c0118c14982f1e3c3df4c158c12189a609c401110530463988c0f8b361aea606c41707e5302e369862a981314bc3274c0784d20e22602c45f1709300e37e889498031bdc3244bff874e0e1a5fec7df004a008414a4bfb8e6a193a5f4c7d717d12fe61a384c697ef167435d438387520e0a5fac0270046189a5f9c42700ed2fc61d4838897df274c5f389d697db141c3274beb97ce2fa643789d297cf1e1c01380250f4d2f96399864e97c71b0c4414be18a1e1ef25efc78f17852f7621a838c924726544914bdb8a2e18dc2ed87bc97b3141c31b4bd78a521f3a4adc99512b52f563c7886297a7184438585170c6d2f4628387bc979f009c011860b0c4d2f3643489b29793009c0108bc8979721b44f14bc98a96172c2a7492b921a263c4954bc78f22184c4314bc589de1e9a5e1c60b10c52f0618582c6977f22b444d4bbd8b3a0b7400e4bbb8f12205a5dcc2510f7d2ede16683f4976b03c40778b7697670fbc35d4bb182be0fca5d7c4730e7a22925d6c8a711352eae0c983f2975305bc35a4ba788ba0fca5d2c0eb06e52e8e1288370974311cc1f94b9f8ca219145ae4b9d914e22725cdc8c900112e663738076972f088410f4b9580ca0794470899912212e4e4768b9180ca232c47048c5918a00225c7c59d103d2e360048065118a265c46f4b8b91d6265c4b44b898b362e1e39b86b0970b10441f94b83889a224a5c0c5290c892dfe2778b0696fb165c2704b7b910a227a5bcc3ef0d692dde12a825716eb002404388c9133223b25b9c8ed010d2dc626e881896df040c3254b6d84d21f3a5b5c86d15652da6561839f15192d9e5b38b170ce62c0a5b3c65d0cc22c1a5b2caa716c70e545554b61963219745994b5d96ba2d7e3348657162d2d7658f86531671) (ReplayFast.packedGroup 6 0x33e270fc19f0dea387603a84329c3701340a64e198b361ac270bc5df0f91385629887d29c271e043bd81f90d2538462888de69c1f178442c4e0d886a224a705c59b1031382602685749c0f166c2f44e058a52193a701c04d029d38060b683f29bff0a6c3e548ed831a1302470c08711da2664470882b105201926fec2cd065537ee27b84e09bf3071c1f94df78c061e026fac2d507e123ae47580869be7163c40c4da78a22369a68bc5111a2d37c637b88a09bdf0c7418d83709bdb11546f5c709112937a6430837491cf01944bf88e69bcf1c3430886369bcb06743be4de389be20626f0c3471006214a464c8c90011377e35e86b098db141c63688909bbb0384283864c9bb71e1c3de886309aa14624a9c99512a53766187830d06e1375e16d83f09bab0fec1f84951933225426e9c0c3031e03726e8c21b0485373e02681449b9b08741f84dcb8a0e1f226e4c6810c95371e12a87930f7d371641a88909b8717c45c5cb8b010d370637e88909b7f0b741f84dbd8cf636ee37b86449b731ccc4524db18a0e36c26dbc1bb031a07f26dac8c110a536ce0f8816d039d369e6d387bc9b6317ac2b74daf868e214a6d6c52b0c8936ae2cc84e09b5317ec42a4da790ba18f26d2c8c11b41368e30088549b43181442d4d9f864a206a4abc99712ad367613483849b370d2c22683e09b332e0c4498d97887a2b0a23ec26f071911ee23e809508f53656288863e9b271b6444181810ea5364622a8d8f8e2e22526c6c0eb0cc618f26c5c5331b13177c42a46ed8dd61bb403b4d878d7e1bf468944b18962127c1c2442b80e601d42154d85839a11fa6c1c65319e536063eb87c09aff118c07f83869afb2b9c2008afa9af70d2c6bcc43706e1311e01f8c469aef11c444e4d75867a21626b9c6670c1633d26b8c32310ad35be511809a9adb07243274d6b8f0e1e245a448eb932e23aa6b4c4dd0b41359e37c86369acb296c6818a6314ae2ef435e86090cae188c2778a471ac31fcc463498b932e262a6afc08701e623c44c789049aab11bc1c64d4b8d7a304a68fc0ad014e141c2888d1e9a930b7440f4d278b3a2062680c6350a992ef65de8ccf9a06298a5deca4b197e35245de875b0ca219240818671145d2ef65338cf71a92019c03586f51aaa1af444182f91a4e1d6c4d489f10ede23043248645148604240818c13145e28fc51b8bbd0a5e14a4437801d148e295c10284ef105a188c667862a977b141c52d8bbd0fae34025deca5b1a9629ac4d489f10f7a20d452f8819177a206a6a5c7871a01352667b8a3b1aaa29ac3ad80ad0156019c03586bd1ac2352437a876f118219243228a4301c214a42218a470cda0dcc43088550c461fac6a54d4994763554535806700d635242218d5e9ac71e3c41a8bb89ac3019c03583951abf1bd46aec8c1148535266a480e10eb6019c03586490ede1bd26a4cd5514ce21cc3ad808b01121af46ae8a430902230c3b7864914760e546098a3f11060fec51b8d4906ee296c05580a9014e091c1288a33077a0ad41af814e9abb019c03588c10de935566aa88a719ed356e2838d5981c2193a6aacd550eb6355e458889a9aab019c03586f49aa713bc2a34d51803214bc086864e9a9f13bc3154d4d878212f26a5c4ef14ad352604489f1021a351e06283f29a8b07843ac4d438a0e19126a0c8b114d534fe13187ca9a7b011414a4d0d886a10f46864d3b8c2232ca69cc579103134de33686229a6b10f44494d3386de1f0a698c373176a0dc2477c8ef010d34be288863c9a5b03840a24d27997e349a695c79710c534a60758cfa9a4f019c03586f29a4b1fec42d4d238ffa28ca690c8b910ad32d61d18cb51465347e2b78a469a3b184467c4d1b8fe61fec52d878714ad334e3c38cd29a3310d444a4d178f1e1ef268ac4870ea5344e33b8d069a2319ac683475b8eb628da687c103076205323adc86d0eb5342e081814c99ff019c4d481030212036a3adc75b00d6019c37a871f0de51d6e37b86bd011a02246858a6b0e861d143ad86e30d5633fc5338a43112a220c21a843d07f634361f98a3e9a1701ac0338cbf0dea1c8c3794d098c1232ca46fc8df104e019267fcd0b1496340c5318cff0dee1af46848a2f0cae182405580a919f228ec51b83a7098e0fec212888314cd342632b80a9014e3422685ca4b1a06298c32b8cff0dee1af405480a7011a022403580670ebe294c3a186f51156290c6838a2f1a13051c0648cee9a0f07843a94d058822120a681c869146d33fe37b8cff146d34064378a5699ff0384525886914c633f632b8cfb8c1218ea67cc0eb0c7533de05680ab10ad33d6277862299e718243114cf18a0e15c2677c6090c4933b60eb8756996b02ac053838f073632d2675c26f0fa533a613787ce99cf20d43de4ce58e062242671c34b06e5338628887c099bf20d43df4cdd874e131a66dc4e70a12152a66cc6131189335e30a8cd586a6218a669c2510f813346306860f1719333e3068ccd93da269404e80cb019e2e32665c7f1118d2e6e1a588629193266446448cb919613ac5cd4cc983be2e4e5c98086998f141c31e4cc5902e16ac2c24cc3906a266a660c1d90882125265fc86d146d32f63fb87c89977237c0324cb98dee1e0265bc3fb110532d615e82691475231e05680ab10a9231646388c49967144431b4cb194ae)) (q (ReplayFast.packedGroup 6 0x21ac55a4e7b8cd21afc30586fd0d4222540aa844f07b639ea768c7910f262dd2767c5291c953b364358b469d971b543688b908c3f217430f87a69d93183430788c49d8f1b447564ec58fce2f12761c61911993b0621e88949d7f20cc03289888a3b132c28e4ebd94b228645c94ebb8fd22c222a0c04503c204aa29fc5410a7e1d4275cc1030c913ade3ca8eb58c2e218a759c1e30eb13ac6127824b16e93abe3608ead8bde1d42755c3b11d53040c1c3425d85320a5c103825c9d4f17ac3a84ea5901e1a7a751c44d06e53a862ef86069d3f11442278b929d3b10f46284e9b8f12218a74cc0e1070d055e0ab8b8c9d2f23ec4714e958b6e32ea749c0a501421d5a748cb3316321be45934a4f949e0054008801312f939f673e81589d1f069c05c817702b13a36275851a9d17240c4774e8983c6234c4894e878da23a1627886229d071be456e4e8195621be45574e7f8f0e2ca273ec90916e539ee35f88630c4a1a8434f878b0f1a1d4405985c916e939e6305863a9cef2aac1cf8a8a9ceb2a2c1cc8aa69ce70f543504e719ce239cc592870d162d39ce37e8703162939c659e8b230df22cc2737c2cf103939b659c86c3165939ae39d873d002939a62f085e70ae9399e21b8e658802123a2b1c5630ace2152731c98f10462732730c0eb0c7d397e72f8a8d074629c272fc39b073229b272ec4dd0d71396e5688823159939660e381729caf0e8c02282989cab2d1c3f28aa49ca707040fe426d84da1f4a728c82316a1393e16e881a9c9b179440c4e4b8fe61f22724c5e70bca1382723c041007a192a722c5e70a75337e3c78cde9c7b2cdc3618b2a9b2f365c71e4e43887a11345614d97912a38b46cb4e41838e05c271fcb5510462d1a71ecad905222b02716c44d1129334e5a38aa5169e334c56b4a2b9c5a28aa71dc1cb0221014e05380529c732ccc33b8a7e9c6f2ccc3618b269c6b005c19282df00d20042719ca7b01d62b22716ce2d162e199453e4e3182120e1a717c2fb103538b632e867714f137464f9865d003930364be86c313e528ae59c8b1f0cbe2a12513cab3155e197455d4a2380e605c250fc041007e1f4a50dc78704a2285e43187c10c6718cc1ba4a13843a0e12504c21b1411283e2ce84e0941b07841ce849694130bf411e4a05869610dc1c88ba29403195468449fd8fae2f9a00ec9c9003927ee4e08a0093ef26e44fe49e593ca27ea4f9c9d113ed27c64f089f293df27a44f849cd93ba27ba4cec9c5133926664da8998932f26b44cb499593b226524c7c9d5131d26164d8898492ff26f44bf497d939a25f24d4c4591819026e4d4809a92e326a44b84963934e258a01dc029007500c64cf8030929b007c4a649a1805a3742029c02900a5013e014804e80a300a40284049813e0122023c09f008d012e04f804a809300cc02440478066011a025c0330095026e4d0809a802b005404d40138026026a008c01101350076506801c9403281400e49fd93fa00724fdca27003927de509801c93e7288c00e49f1945600724f7ca1f00392676504801c933327ec00e499793e600724caca1b0039263e50b801c930b27dc00e497f940200724beca0f003925c64f8801c92c727bc00e409181220072047c08f00390106020801c807f00fc00e403b80760072018c031003925364ce801c8127024c00e403d807a0072032c94d00c900264a68008922f253448b48dd929a2372043c97f010d23464bf88d0922b25fc48a495d92fe25f2472c98f11c9234e4c788d2919f263c467493d931e2572478c99511e123364ca88cc923b265448e4903932a240a47dc99511f5236e4ca88da926b266449a493b9332261249cc99912e124de4cc896292532664494491b9332246a47cc99911f123ce4cb88f2924f265c4934921932e248247fc99711fd0d5649d8354926b24dc1aa48f3926a0d52478c93906a923a649e8354810f23cc04348e591e2021a032c8e900c9238e471806491a72394032400991a60022468c8d10011233e4678008919b23340044e25873638926cac6611b292ed601a8bb496ef00dc5bb4d8b8082362a6a8c0151aa136063c38d8098631e3c6184e2b876235fa714c8b3192503d601a80f4866b028c19a433381460cca0f1c0a103c5079e05081e683cb02840f2422b804a08aa114c025045103de01a80f681e700d4079425b806e096a12cc03704b1097601b825c8a3300e428c451d8072147228dc0390a3513ce01384f28093008402440478042011a2f9c0a50be517c605285f08097008402540d1804603426e8c2fd1ba1389e3f588c6993f00bc64f4c9b805e326a29dc0410a7514ce02085328a6f010429b4539808214e229ac0410a691406017850080a700ec0294607815a181a06dc02b01b5037601580dc869302ac1a441fb815207ea100c0a90401013e01d804e840702a41014051807601425e0c2e7178107f605481fc821b00f4086410f807a043a13cc03f04f109ce01f8272822300f408844fd805e13f206fc02b01bd0916016824483ff02a40ff4277807e09da13dc03f04f509d601f82748a0700bc28144ff805e13fa282c02f0a09090e0168242847f00b411f4241805a090211ec02d047936de0548db69ba700ac6e94d698b7635a2217c02f085d389633280eb06ee0dcc1238861198f331c3e84e23845e08dc1704e218cca) (ReplayFast.packedGroup 6 0x2dcc4498f31908220f455b8ab90fe23cc27a9cf4f17210f0e21e8aab089a2a9c1d9844f08a210d43698a3513f226cc44183fb0806101426081d1078619ac7a78b9116e61c1c3a94f4f905a219c55a43c3887a2aac2268aa70da628dc53783c3155e1c0c329875298472acc3698a3513f226cc334888318263b941fd8403080a2aac6118c511126225455787091e9e3d4476d8841107a2adc55c87eb1e6320644288ca1189a3cc276dc6690da62dcc47580871e3a2e4449789910006001c41485b10b6a0cd442187590c561f7c7588eda9ea328d44fc89b3156a20b47a68b91155a2dcc4208ecf156d3d3e36986691dca220c1fd8403080a304c5558c2318a22abc44a87090dee224c51a89f9136629bc7598309108220f418d8ab715723d3c6178aa69e9f28d44fc89b3079e3c845568f4d156a1fac3e5826f1036214c17d82de9d673b944758f35121e16c47594f4d9de213bc41682251e9733443114c238cd21b4c51a89f913660f3c21a8451089e2dcc5c888290b6216d455c87590c46074478684c3040a0d1419f8c228d3b0f8434e88949e93161c4b3806513d600227a3c1ad0172056a7a2c04502553d0e0d981a902553d060db870116e53cfe3c387db0f4d3cf600989849d5b004c4f846d78dae3ab279dc63f0c6e02f40794f398162185431d4f3597223cd45b94f378bda1d5a79ac7071dca2f2c36b8e890ead3cce0118021000204a2798c5950c0d3cbe081814a9e5b185405c863a9e5724340ad4f2983521d4a793c90719753c9640a82c89e47200443e4c218e2a308278fc5d90c6d3c6638a8c669dcb1c1c7724e7b91d63c645b9428d9cf62afc55e828d10ca2aea77dc4f117253b4e3c48ab89bb7033c096428d957a28d44fc89b315662a2c3348ddb1da61f94449889518a2176c37b8709155e0a345558e77119608941138ef5065e0c6c24a8c2f0e9a2a9c77c81e114dd3be67908103155a193c27785070a8d3bd633488eb16e63b2c78686250c4613c42758cbb019a2322465ca3513f226cc7778b73010e264477c8ef514de078424883ff07fa3b9c065861f11953bd67908aac851b2a2c6ed87e518a22abc44a86f70cd23bd411282271df60e8c73a828d14de040c32786490a0e1a0c5568f1189de152a77dc7e518a22abc44a87091126176c51a89f913663bec5378f1d10820c4418d8ab7052e01147678aac9df731445578893146e26d477d830910820c6c55b8c2f154e0ec40818e2b1e020e2277dcc51155e225438486f71126176c3348a3513f226cc5b98ecb1e422ab42778ef79e1a188a77ac4851516376c3f28c51155e225437b8669146e26d434b8ef5071e0e8c73a8a6f02063c44715864f0c920e2423086831dfe2ab455b878717893bd63f28c51155e225438486f71126176c51a89f913663bbc0438f1f13223be45568f2114de3bd41a5837104a2091c78b8ab69deb1f9477787090bb619a477a8ef71df53c86341864901c2040c6718aa69e3f187c4758b73128a232c1a980b3019a103c1f04ddb8cd22af451a89f9136610d4228844d089e10f45538aab10d62ad47888a6f1e3e0e8c6ed8225044e3c7278fca37136a1c1c5e588910ea220ec35e8ab9103216545f9888a9e3b19a44758b731d963c6c78686249e37033c0658f19997613a44644f13926e2dca6edcabd087a2aac4358ab50fca1134553844f08a210d43348a3513f226cc34b8f131e2229bc78c8ddb11223c6c31384ef155a3bec63385d9156e18dc3f98c4d155d3bee5b98087119626441a98efa9e37217430487a71dee186c7724ddb889e11342288669146a27e44d986f70e0e1c0c4478b7311aa2abc4af8ef70c4a189c465874b09de0d4c0938aad1bb603847028ab69def23bc4818b731212218430780f7024e0774773815b1ded3c663f28669146a27e44d980cb0c3e232c5b98707188a2f2c6338891022a047c55b85d90c760a542a68aaf048e2ab478bc5290fa5232e78a88630f4e0d444654f158f1a1e2c4644f1187623c441c34f138fca10f4555844d154e113c22884350cd22af451a89f913660fec1e88f1314de3bd478a8f170c4a1af44454f1790ba1e9c17c861b0ea61d440c08bcb1dcd3c5606780cb0c3e218c3c6878b118a2514207c2f9081d3bd633487070e0623ac5b988ef128a240c17c840f1d9606040c28ef50c493c4e1d884bf065a0a4c123838b1e2303840818f03155d3c3e41a8b369e1b183430788c89e1723ac5b988ef119a32ec76584e89803087416f468581c230021e1c3c30d0a3c2c43e4eeb86e222544498ded04921c1c7754f0b9c56040c324864b070e0e2439887c708c2004c13a4f098c122c8a783cb01086e2b5a782c10318c93c0e3818cfa9e033bfc137864f0e623b7a632c68318c93bfe13785311dbd3be63f38ef917893bf627786269df7218c77cc7890f0e210a77bc2ed07c93bd630780f7024d3bce0a886b49de313bc3f3862310ba2f12777c31106360a4a776c4d110c53bae46788cd121a23bc0ad831707cd3ba61fd815107c13b9e4758b7319763b2c278862a89d3183427486229d170dcc6f78e8b01e93b965e587509257056c49582c89dc70b4c40d4ee183b2124276fc015002200fa76ec045052d3b6e08f82969db316ac40b4ed7808a153a76ac5e51ad139ee55f8ab3136627e451a8abd1562219455d8e7b1da7))) (q (q (ReplayFast.packedGroup 6 0x17f46444fe98cf2198c58f4fe7814a027c2a78a449fcb1c44448425d866a09727f1c70d16313f8630187849fbf0d142614fdd8c161a827edc34510ad3f6619a829285d3082417482c89faf146c31e4fd581c233f27e9c3df101a224a7e8c6571f1d3f3e2aa84db09fd3f067e08b7291eb23d438c4fcd89be178c2994fcb8e561c9c76f4fc98192189a7e3c0a9015a2ef43c04fc589da151a7e0cf1510c51d6e7e080a9015a1d6c3c24fc383f219fc6874fc1815202b43c14fbf807200d431e4fbd91ae01227ddc06512dd3ee64728b7312f61c643058b911f6f13b47d9c6c70c453ec633f8eb89e77198479d4d019a0204aa7d6c20d05910a362da8cf2842b19ec5c040b7851a2acc10a80b7117e2aac7c4c6d318253d667608aaa9eaf1ef442e86369d6719d428e4e738db2308e20288829197364c36b8cba816f085443f8abf146a27e44d98ab315160a3455d88c3090a02dc61186f70e121c1c3818aaf1ce62ab433988931d662a9c73a834b06e630bc6f78f6501c209245b988eb125e3ecc32785071196246c3f480451cae038c2a5822b09ce2322759c6730e062abc38387090dee121451a89f913663acc41a884116e623ac49d892f1f663d643698f569eb31fa433983a3008a395c14b87bb0a9615342d687491106100c3d288309d670d8c2428a3513f22adc7598f5914dd3ace3f483a3008a3acc775c31106360a5a759c8eb11de24bc4918fb304b939ce55d8a3513f226cc5598a8b112639cc5538e75069630bc6f78eeb1eca092478e8a6e9ce7121451a89f913662a2c7c48ab710821b4c4418403080a39cc3348eb29ce70e8c76d4c23912a02de2428abb146a27e44d98ab315161144226844f154e39cc37b87070e06223c7b188eb11de2abc48d892f12463ec47d68a6f074619dc6118aad008a3ecc72b825d052e3eac05b878705ee08aa05bc0450f7a141c285864f1d6203841a98129016e218a7d9c2f30669308e5458fb1146a27e44d98f89156e3eac3698c231e393e263f98f889f632a2c3ea87e90fbe2ab455b8f898a523274674864f02122662739cabb146a27e44d98ab31ce619cc7d84e7395162ab47d98891089a2a9c21a8abb146a27e44d98ab31f120e3c1d18a6f1ce63ec27c4c44d154e113c2288435090a2aec51a89f915663ee453783b11f1220fc47588ef11ae24bc48180491f6e0a5c14a82ef06693ede5378aa7048e1eec1c58103144e3cec5574f8994de2ab42268aa7089e11442428a3513f226cc55b8f8911d623bc46b892f1246012412e833500be018c7db4f898fe628dc4da85c70f9609bc7c44fb9946a27e44d986771f613ede227845111aa3a7c7dac9931056210a7d9ca8b15761f7c55b87d5146a27e44d98ab3189a289c7d8cd930da63d4210acabd10ca08527b6c39d0e9b078424a4215957a2afc51a89f913662acc545828d157619a410a87e911722aac73b843d1d82309c4498c510e122abc7d88a6f11961d345534ef98506152a465c6691ed91d3637b81030c9e141c4358ab509de232c77c854b0e9a0a2c24a4fb1887a0784798849507fe0ff41978b731d962e442f787589eb3040c7ac8faf8a62193a7b6c34b06e63a2c30780b101723db43124f5987623aa42318f589f5b10d42268eab154d085655d8abd051a085445c8e76842b2ab45598abd157e0a3410a8a6f1dd610f445c8aaa9e431a0c75c4eeb912a314437b8f21155d085655d8ab30cd22afc51a89f913662a2c1468fad155610f46c381e11e622254613889318a212541ff83fd0e120cbc78e8b7311aa23bc001800706a224244af89931206056c775851907ce03dc1628215041a04ac421828f0f813eb645c8abc9f571e4c12587be9f5313742dd84fe9e6310f47984fa783a21d527d2c5110a8d3e8e46d88e29f43182c3114f9f8a123e5a7cec1df030e1d4a7cdc0b101e93e6618782969efb3df40f24f978c2618da7cac82f19753e4e4168f5e9f2318444314f8f8c1218da7c6c5e30b413e067c086b09f170bfc40d4f8984e238ac76f4f858d8a3e127c3cb510f122d0a7c2c1530d413e0e022854a9f03071c35c4f7f83c63df647289129ef71d5c2d787529ec31fa40228f609ef309c43e94f778b6e1d427bac26b07091476022854d0a3a153a7b9c251185d3dc63f68c4c9edf1e343c585b717193db61f383e105d60c5c7658b729ed73d9c1ef4f6991ae011c2a64f678582206a1e1c0a501421d62146c28d07862afa7b2c40305da0f7a7b1c451089e2dca7b0cbcb0bb215327afc82f17213a8e1a58ea29eb311847a94f51912a113c22888830ea23b9420185b117253d3e1ef83e306a6056a739cea9144d0f0e1e18ab10c162acc37e86d3112a39cc4414c238806220a1e1cab318462aec1e18f4f1129308e6118ab3151639d41cf83a31eb229bc55986690da628d44fc89b318a2224c44a8c27155e1bdc38481030c92193c3418883080610147598f51108220f455b8ab90a621fac7aec85110323d6e2dc86069eb3113c22886690da628d44fc89b31eaf220c20184051d653d562008f3183c21242611cab31516308c55d83c31e6222527a9ca370022005400989989e632acc5458c2315761b4c441840508060f0c4498ab30e062abc3838709146a27e44d98f311ea62dca7a7cab30e062abc38387090da6220c2028403146a27e44d98f4f1722) (ReplayFast.packedGroup 6 0x27a421a88a5001e003400589b510d227c485b89d10cd221b44f286d310de275425089c11372047422189e920ae411285bc4a1138226e408e844313d222c408e89b90942270422190b713d1047608e8fad936a12844e089b9072a3eb2090c9a7133e007c3e087bf0bb22dcc5c884f11e7e08942db8f0d0c460484314504f90d226d2143c6c9110504764da8fad13720dcc07089b509422704036802b0052003c006800b10da21bc4f289d5023a27443698669105e0a1c00e86490dee407c689904e850f12844e089b9134e007c07580ef20ba360c67784f11d2e034208ec9b510de2754005800d001e21b44f289b906e603841b884a11382269c4cf802b003e00b408e8491092a0fec2048407050e0d84865897d1876272407580ef0cae26b41de8985049209fc8128f6ea197003c006800b0c161b2443190450f0e19b432b867113b2267400e8c6513590476070802b0052003c006800b03a204740a3899701d6045400e90c9187625f2864c60b0d921892863c7bb0c6d0bbe177848ea18b099c3e850c383be1242860c7f50f9542fe16d83f8a17b175c3de50bb886a229285cc2db104142de21a889ca16b0b6c23883f89cb312844e089b900da003c006800b086a10dc4bf889f07e61c8c72c50b3849a0dc2143c32d048e00a401687d5050e0ae44d8450d8e2a143431b50b189de27127b7c9a7133e007c6798f6f0f4d42be2888cb30a8e1bdc2f5877aa15b1c7c61d864f0cf6141c78889c4a157269c4cf90a7912a309c47a50a591522272791c6f91c4130363378d4e89430034005800f094241ea34ec8bf1e45128634e89b9181a27a4242802b001e0034005802d136a21b420889e506c221bc1c783b9077627544c289970fca12844ca878704a21efc416882f0f0e0f3c4d3899f001e003400f800b107e20d442089cd1036206416082db214a220c36486dd12fa2e442cd8b730346026a852c82d105e19c44d3899f003e220485380cf03021894315812710c21e9407382171e1a2dca250c69d0016003400789b510da2794016802b08220d8443789d5077226141dd89970fca19c485284a0a14f269c00f9078a14b01bc007800d001642944ce87f3214e0b84854c3250f95429e16d82730f954296007800d001626144ea84ef008a152c283904705b609cc3e944a1801a26d4016802b0d3a10441b083b907e2116c22e84a5094209cc04d87d30bbe215a851c3fb21431af4441509f907623aa84ec5e30fa5426e22a8373213306d444a50978166056284ac16d0d69424e1f8832505c1424622a80e706e5423e01780290c0a19ec2bb508d8dfa22543508435211705441f9507d91a6251a7f7c8b919051a76007800d00161a746e8d08113c91a764de8dd1136a1a747d6c86913c11a764dc8c0d136a27a4226834b005600a4007800d001600b47d6838f07360d844d6886f07f607e476d868913aa0514328867f138a044471d89c909de070c30486230d7a1a748184fad889a0d2c4d3899f003e3d944498e2d184e0dcc1b88def036a021c475892d10de27547d68405105a32ea7d6c3df10463eb276dc02b00523fba6e8c00f001a002c4e88999181a27a44de89b9089a0d2c24289a7133e00ac007800d003e002c016886913e21b4c65b8361071e0ee41dd8985132e39cc7b28ded1126309c6f78eda981b26e4007800d001641f484189e52112117c233846901361cec39b872d12fa30344e48611001600340078dd120f7278443489989ba3002c006800f137a0d2c6e889b510de41ea844c8b31139421e2668584a10b32dc1f95083801e0034005908190da266224cc02b0052127424c81449e531c14794507f81e218ea83ec00d0016003c4cc802b005a229444d849f094a0d8283dd04513a941e64698947081541de39c86b0a0eb22cc44f5073801e0034005886f1331415e007800d0016182c3049056a0e3105c1f8506f88220fc2836c38f056941ae37b88a4a06703840819032a0d311446f550678cae33ba832c0451389418e24a8181091d4186454889aa0bf16b42d78cf2a0bb416c248818302fe33ba82dc189030a33ba82cc6830c91415e00e873312f9415613284610715414e2298def1125414616d881a823b0744070802b0052194408e904f828e26b2826c44306e1412e2b8899ca09321744d3899f003e1b6c36e861b0f4e20bc1128cd0a08f27544eec82313b94116431879d0c45410e2f881dd0eb14106232889ca07f0b7c40d89cca06b00a40169034a07b1cb45d6503b8392051281cc6f719f940de0e88144a06b0d1c15f503399fa2722818c6b512f924667648919045140be3e58321069140b63c5878d118940ae304865919f140a618e8b92a04f1f040748eb0a04b13c42758b8ca04700ac01481ed01fe0512810c20303f61d940df889ea03f07040ff501d84a21e441ba901b81de233280cc7e10f81405e4008576a02b145428b8b74a027136c29d501181d62a22807c3f305fe0fe2189c313041a0b1a806c40903b6125a805c3731fea11044755009838207ea803c46f07e140165298013002227ca801c6b50d76067c2de8076a00300e45c88ff89fff218c1b983710f22038c0738b769ffb1cec4524ffb838604327fcc5d71fef06dc5b94ff586e60c641ba4ff38c26142431e4ff18026005401e4fef83f2053a7f6c71118cd3fae40488309913)) (q (ReplayFast.packedGroup 6 0x9d41c250fb801e0034005802d005626d41b083fb20e6275443689e510462734036806f08620f3c87e899d20e627543ea882d023a0d8c4d3800f001a007c0058883105e1e7c3d286dd1976200c87d89852092189a87ed07313aa0fec41683cf023a0d8c4d3800f001a007c00584ef0f3e220c35e86d30d921b744e8897d105e32ec87d86270c12007438f86b507da206a87dc61d10c602d410588f2a1f3235c02350f78a16152a87ac6d31b0543ce0708126a1e311bc44e50ef888e2e4a876c46f12fd43ae453889ea1d3184437c863a89270034005800f092641ea873c6d319e5124e24989d1071e2376015800f001a002c01688dca1cb0d844cc504b88ca367281fc60910c523764da886d06c2279424cc3fb216d124e439838f20e6275408e806f005600a4007800d001600b424c8995092627ec2508997074626c44da834710da0d8415a89e508220994411903e892741cc4ea87870fae1d1c1c7802b001e0034005802d073e0e844da89b1135a21b41b089e507f6124c40189c509de20b481b87bd0a8e152c2e785f3008e23744b75037823a003c006800b0a0e144400e8edb820619fc3254493a0e627543c3811d005e00a4007800d001600b415f82bb065a0cf412387c10a0e124c1c3810301fe272404d85110bfa412a249c11d005600a421a8381206e124a24cc38f023a00a4016849913820e7c4d887f504d20aea24cc38f1db612644d887f52069126608e846108c6026c1c7802b005a0e8c4da89ad21ca0d841c084989db7230408e8873071e00ac014800f001a002c0168387070a36741388985074626d44d6886d06c2408c7e18edb13ca0fec04d8689206617f437b88830d7a384a872c11d07121f4c07085070a62272486fc6090c79128608e80291f863b6c34484a0a1a31cdc45250cf835206ac44a50418702193a7d6c3b11eef040c62b4e95820619fc61d4e5988de2292696c32904e933c61d881f9097926e613a838c8e9f22cc82044a1938a00ac01489c90d261a3c304851103f234b431e430d86320c34247411d936a4344007800d001639644dc8fad136a12844e08029005a33c42478491065a1d3c4ce90e91392047440190df057e091c1de90ce823b12844e08fad1cb2003c006800b023a194467884910e9e267487489c921ce123c17989a7133e007c4c2832f21ca3a544d6868913a2076487588ef11c61c042d88f76a1d7003c006800b209e27c44dc811d0ca23eb425089c11cb233c4248848f05e61d3c4ce90e721d227244c2832f21ca3a5430487e5133e007c46d88fb0092034431387a509d60a5412488cc9d2b182472c89b9001e0034005904f13e204743288fad094227044d3899f003e03ac0ea8e2106ee18f42eb824911d63a5473d50e9823a12844e0800f001a002c341867b132e07844e850e79cb226e4007800d001604747d6834f06e6038c07789ad0d060072872c00f001a002c08e86511f5a396425089c103be41744e8867b0039438e1a7860f10c5437e014802d10060ae23a7c00f001a002c82789f10fc612844e08fad1cb226e408e865119e2124424789a7133e007c17990df030616dc4718cbb123a1d3c1bb8371034e217c1a7834d119a139c3d3822905160cbc2a7854b0b9623aa3a7c9a721be16dc00f8fad0942270472c800f001a002c82789f1023a1944678848f05e612440c18b9112d624c43f1830d06660a14277854f0a961d3c870c5cb0be5437e7d684a113823964007800d001633c424782f3136a437c41690d4a1bf003c006800b209e27c43f184a113823eb472c89b9023a19446788491134e267c00f84ef0c56188c0bf88610c1e183430f88e306e2081c4664cf19372003c006800b209e27c408e86511f5a39644da84a11382269c4cf801f10da27942048407110220b465d8cf10fc613bc315862310c2187c76490dd840e0dc2678c9a709422704005800d001e26d41fd886d13ca102400f8407105a2e444b588e311f622044dc904f13e20474328899d19e2274486d89ad0d0627243048cef208a0d3c06850db83c2344c86cc7590b9a17c2678c9b5005600b4005800d001e0d844dc904f023a1944250802f005219ec34486051392265c1e5860901d6200c678863ca1af13945c650d590da279272cc9b521aa002c007800d137212844e0844313d210d4243811d0ca221b44f28e5913a21b4c83587529cb343541fd84a1138226e422189e91162396286ac4a1138226e422189e9086a227445889d1001e003400589b510da279485bc6d311050476005800d001e26d408e886d13ca21a443789f113aa435485b8882a1ab002c006800f136a26e443689e5069a0d3c43084a11382269c4cf801f0812101c440882d11c623ec46684eb0c46434e314867101a142de005800d001e26d44dc886d13ca1b6c36e84a1138242dc4f484431f5a269c4cf801f1126309c44a8491091e0c440d582f31725434643789d4a16f002c006800f136a21b44f290b70d7a1b4c4e886c912fa1c8c85d88811f5a12844e0849103a222c43bf50cf932e43360758376a16f002c007800d137204741a5897f216e2744865c8b11aee227444d84730e5a026a85bc9b9023a0d341a78861136a12844e089a7133e003c006801f0016220c204840710d221bc4f889d50cd220b447188cd20af13ac311411d937212844e0811d0886) (ReplayFast.packedGroup 6 0x3a407281db1d620a5414b8227065e04820c5c7db0a22026e2778f8280db41cc4ea800f001a002c08e818b1372274474a8997130a1f6c0368c3b215a19ec832406da0e62754007800d001600b408e8493208e062c79889e91372274438f8e95221a26f443689e5132e26143ed8787134e01b400f80e106fa0dfc08581fb013627142778bc5008a3b5c17b8129105a43f40678fba813741cc4ea8787001e0034005867b211e181432287830a0e14944258ce701360cac16d89cc9373003c006800b1e6227a44dc8841107e266482389c1005a41cc4ea811d134e267c007800d003e002c1d683ab10da27c44cb89e503c21b4c6898759105e220c38485b108122e4a4dccf3113d2310408e907313aa003c006800b130a1f6c3c3802d13720df45e8864e93733cc44f4811d20e62754007800d001626143ed904713821e1c3d98493134e267c00f89b9013209d41c680e10206265c88681e110da27943df87bd11262244095824f1ff20a148068f9293731ecc4dc8f3113d2047483989d5001e003400589850fb6411c4e087870926269c4cf801f01360c248558997221a078443689e50f7e1ef44498891048e3fe41c680e1105e20b40958b91050a4032855c11d001e413e0818eb90c9e1a0c29a4f31831626f408e846f1b7126f60c58697023a18b4007800d0016411c4e0802d092626f44da83ab132e3cc482789e89e6309fc21e8d351e62124442081d52155413e2499047138226f413f800f001a002c016811d130a062c4da83ab132e41cc4ea87db00da1ccc82790bb13a219ec4e28045215a0df4085889f02e21dbc35a50bb83c242ec248504f823a1ccc324837d1149062e82389c1209e26f40c5827fa20226d20c5c00f001a002c83989d5136a062c41790d48317003c006800b130a25f4827818b137a41cc4ea87db208e27040168493023a269c4cf802f0052007c1d683ab13e2265c79f82250c16189c31180cf019616dc35f8b911976274446290f7133a19ec13f85070aff18142b7427fa0e627543c389a7133e360426c824f04fe15fc5b9843b091d43de02290f6831726f483989d50f0e26d40c583511785062e4de811d208e270483989d50f0e00b4007800d00160eac0c58996a203003c006800b080243520c5d07313aa269c4cf801f0c1613c4275886306a6233447186cb02a6076c067818aa09f002c007800d12fa0474827843508de44044f485c722164436006800b001e2662885d047138241cc4ea89a7133e003c006801f001621b44f2889511261c4c42088eb105e20b465d9109881242be3678882a09f002c03687b3137205cc007800d1332002c007800d12fa21b44f2903507e5411e016811d001e003400583a7133140d61fd8286937304740068095021626e2819c71311293746085838c93bb208c4f244a181d2039480a402d894227740168803206900b6007800d001612846e887f3005a266246ec60510ad00b683989d511ba277408e802b001e0034005802d06c20fec44188230d9227344be8e0b20460e1423084630135408e6cf82749ba3237425089dd005600b44da8361093227444d8c8c121fd2376007800d00163742250c4a111ba2742250d07313aa2714277800f001a002c82789f12216272467989dd023a00ac01484a1204607e40a290330dee26c44cc503182e21ad24d8c6bd00da00ac007800d001600b44368361082227940b886c92061128683989d5138a13bc007800d0016413c25087d52216272467986bd0c12277408e806f005600b434989b1136a21b41b0841113ca411c46090af22122762885c9c5023a44341c38385021641cc4ea84ef13ba01b4015800f001a002c01689b510da0d8420889e502e2411c8858d9f0135443683989d5138a13bc007800d0016277408e806d08b21184231817101363744885d073001e00340059047182225f4865c60b0d92188a83dc4c1109612f2824c611219526c608e800b070a0e24231810e8943003c006800b20f6277425090351361128683989d5138a1f8c43989dd134e267c015800f001a007c005802d136a21b41b0841113ca0fec24c882d11061b7441184ef13a2412441789cd0c4e32ec88589950f0e3cfc2508863044a265c05a804521ee2312885c11d00de00343e59109903609c416f5107906a224a882c5eb22070cb442a50e58bd615c24eec9dd001a002c007899900de01b4015802d06c221b421849dd8056003c006800b005a27748725101823a11b4235809a9f4b41cc4ea85eb0c0a27142778fa493bb420c4ee50ff8c0a214287dc5071b01432e386863aa06f17f442849dd801e0034005907313aa27944ee800f001600341fd89e5206e267487d811d005e00a444186d313a2181484785711392141c304863d01c2206c1f48386a06f43ec007800d0016413c4f8907313aa04744d38029003e00b43f184ef105a20bc44186bd0da61b2436e89d112fa01948658e0b12de27a487e854f0a8e141c3e489950a2240dc00e89970e3e011435a864f1362070c15d8265013543f65e585f2a1f7003c006800b20e6275408e89a7133e01bc036802b003e00b43ea89b506c221b41fd843113ca208c4e6882d21f6220c41786c90dba25f465d8e0b21fa27142778bc510ba1e343c58627118a032c4d6881b07d20b6c1c380ff013543f640187f31036047400683e905b6)))) (q (q (q (ReplayFast.packedGroup 6 0x23544c9510d8d861bf4351510b88e22292813cf570c6e18fc41f885d0c2618548134ec38c2e3b0a880c7270bd143b634f8fdd112a17540d780b302f20c7447288ef16e624344668f1502b239f61a888629b871bf43348dc10c4613c42778fdd112a3b943a881af063a370a0bec6a70d3e06bc0be8e7ca1ab1fd485dc2670f9542c636b87510ea617b40c08b92a15b11a444f50ab88ce2272847ca3b0026004400a89f6a1070d1c42d5073910641963a58490a08f224c61390cf06222dca817caff15d635e456a50038c0a23043c24ff78f961f24291826f00813fc6871834d11993f2e032898910613e962268c4306e1265e5178013002a00444cb4f9783be1b543a94f9396363dcc56e4f3f89963e5a005c00b20053cbe0058fca9e37002c7f84eff80163bfa76fc00b1dbd3c060058f008123002c048408f8016023a01ec00b0079024e0058092807f002c01f4e478016391a020c00b0081287e0058a1e8ddb002c3764bf380162fca5ccc00b173101de00580769acf1c344484bd18b76167a4f0c32d057127660c8817093ab0bf416f49c5833207f24e0c5cd1fed26d63818750935b2f6c4d3c515133f162426c43ad8f0e00b408e83ac894318143f98570892718f42eb863a875b3ac45b9829305e62e4208ec24f1dde1efa016c227044a2e32015c3af08b23672014c465003f0ebc1c5400f81d6049a006c10b070d002e08e800f001a002c00f89b500520eb41d589f10ce2265a014c9b5003e194408e802b0052003c006800b10d227c43388657135a3cbc00e401f823a003c006800b005a007c25089ac805f091c7b7401fa10626d4249800b001a003c4f2802d023a0e9c4e0840913c241cc4ea83a9130a269c4cf801f11023d34017899c8927002c006800f13ca2784249802d023a26d41d689f120e627541d489850fca0e9c4e089a7003e2f446b3900d141a20b43d2802f172227144e8c96b00df011476b90e10a9500be01789d9023a00b44da83a9074e01bc3f9902f13a1359e007800d001627941968d6713a226726b3c00f001a002c4f2802d023a26d41d689f120e627541d489850fca2f4414587a51dae152c2e5907313aa20b44f089a7003e220c36986dd1f7617ca5e8c02f13b2003c006800b13ca00b408e89b509260eb44f8907313aa0ea44c287e517a20cb46b387a721622746016811d136a0e9c4e0802f13b21fcc42a85eb0c0a27440f08efb8da61d626b3c493005e2764007800d001600b408e89b5075a27c41d4898520e627543f28bd1065a1e7444186d313a2359c14a8045133a1fcc6d8c60510a9359e12382850fa61f2c28387f30a9627125e8d07313aa1f94007800d0016395c149899d13d3091c64349e1801e0034005907313aa420c41789e49393070c08749bd8fea3152017c02d023a003c006800b005e0ea44cc49b98a22062e3088d66824314d4327406d81c20e32017c06d1392003c006800b130a411c4e0907313aa00bc014812113a218244dc8bd1132e1a440f0818b133a26f431b8db10ead26f6007800b001a41cc4ea898500da27244dc89f117a2265c0c5899d02421a444e8802f00521bdc38186f913d226f4283856f0ae6212444d49b9801e0034005802d1e7e0472090c00f001a002c090897d20e6275403689c90c22003c006800b130a1f6c82389c10f0e00b4249811d17a2265c4f08225136a0eb44f88bdb1e6226e46c087bf1f2641cc4ea87db134e267c00f80cb202a0cbc18e8297023e12524dcd07313aa089411389a7133e007c127828316e623ac4dc80cf1e361b1c5c849e1801e002c006802d023a3bec4f08f3f875a266277dd07313aa003c006800b130a3cfc27584f10fb61e1c5e8899700da27243089047138200b424989a7133e007c43983cd17b63cc47d287bf1ede3bec7778cef16e61b2c5c84fa580da272483989d51e621844007800d001626143ed878717b6269c4cf801f1d62032c7c9d0c921a93cc60748f309df7032c06782950526045c77d8f318e1e33ea5e8c00f001a002c01684a102390486007800d001600b408e812109430eac4cc412180da2724304907313aa1a5c3a3800f001a002c4c287db208e27043c3802d092604744cb910d075a27c45ed89bd17a21efc09080e901ca3cc42508225052a0a4c08b832d1df633bc36e8fa510ae22dc4f24f31908227a413fc7231aad048683989d50926411c4e0800f001a002c4c287db005a047488683ad13e21d1c34b899717a23dbc03689c90f0e1efc4de860917b633ec37b827f1e62076c09088411aae27a27b7c331044e0a4a798c06d139241cc4ea800f001a002c4c287db208e270424989a7133e007c093812b019e032c77d849505260c7411290149df741cc4ea89a7133e007c198832f05163bec7b7427f8dee0474007800d0016075438b81b713d21244452827f21d92f464de806d1392182483989d5001e003400589850fb61e1c5ed90471382124c127824b094233ec5e881d5036e04ac142849497a3093c12584a10c1241cc4ea89a7133e007c5b990151272032c6778627024e13c40ed8f5f0dbd12864d3899f003e12824dec06d1392182483989d5001e003400589850fb61e1c5ed89a7133e007c31e8d810f7a03a4072824f1d622dcc27584d9126e16ac4058588937341cc4ea86090c4e13ac3ed8787134e267c00f8129025a) (ReplayFast.packedGroup 6 0x210452d4bbd82ba02a43448a470cfe292c3288d5d14d6340c531868b197e299c0898747013a269446b890f12d232ec0f2875b073e0e54519804714762ef452d81198fea04625dec7dd0a2243f42a6475b880e0bcc24b41178db613b431140a99aba29ac6818a63197e12140ae80ad0152029c0348067022e292c5de877d0dee1d6c14888951476040c1d581470866374c686475b8dee045c52580a9014e053c0a68cff1e3d1a2e6ae8a6b088e1a2c5318d6111291a2e0ae868b117a1d6a78fc291147535866ae8a6b02ba022c044808d0e2e1c4c5258bbd149e19fc89a4d5d916233da666c39506ed1e2e69c869e8e374114279415d82ba33da249c08d011602247a9415d82ba22f4531415d945e05741d08d5c82bb32fc533815d0db61b2436e878b0c1228bc32c8ccd14762204075849319f21d1c6ae809d134a358417980651722260478f871b03aa11042484f1f93da02742219047092135864f6809d091e10fc22184411a8323544c0871a999b1e2c51786590c123334458878b197e299c51786591182290c4398089011602340ae86c9149e1af4304862d13da027453581171a3e1d8c3498d41037232bc5b9889314b60c443f9848f1fee10045d48a3e9a8332fc533815d0db61b7404e808b011226940468b91105e447452b4d1f81d21c5c31d4ccd9842350251bc5db1e3d06e64f6809d088a111c5b9415d946e1e2c3048a2f0cb218b465f8a67013a269445e88c11162298c5218a6b022e1a4c31280cb019e188c4418c130b6a0be44698b91121a05740dc8caf1ac2296a657c9ed013a3c645b98c85888a312a0dcc0e90e2e433c22381b8946f35043c5870d0c1228bc32c8caf14ae27b404e89a5146d1e2e525878b14c622f4642478b945e32bc52b8671149632fc53389ed013a022c04489a5011a1e2c37b87290e3e29ac52786c90c1628de3128623112213ac876478b8ce228dc5de8a4b197e299c05680a901160224046877d0cf6291c3f184ef116229ac416882f1182290c3c5912f199a432c5274ccd997e299c52580a9177a02b43be867b148e13bc416882f0f16208c52f89ed013a269435a86b102a216746668c0d0c4e1b7444088610c1a183c47188cd040a08244b883e51a3d333665f8a670e8e02744d280cf00ca239c4b7891f21fa3b5c1148205041625c4431816f0c3a448a3c5c85d0f161e346668626a05316748994a378ce22ef45258cbf14ce27b405680a9013a022c04489a5011a1d6c3c08a370cf61bdc38f8a6b148e293c364860b0c4a033c31182871fba1a7c448889509da0be40d785d5205144ee203848ea273110c5d251378b3a1ac289ac0ad01521df438f8117149544ce1028970a26321b47a9512f8fc62f12896c1d70ea544ae179848e854f0e341538386a25305bc1fb512791f60342892c69f10162242891cc13147d447e42b88b314853f1e0bf8fbb9f7617c26b2c96b0be1348e3308cb29a3f05bc51f4cb582de1ae2642c67d0eb528de52587291f8d16be6e682728a1b100489043838cae437a08bc657022d046605580a704d20ed415e4117995e32143ea8d23196a291c1c18a5b14ae359468f80e10152029c30484ef0a1a188c31380c9030e28dc0a38a2f023203ac07481171476153c2d7911ea24321b4533511f93da02744d28895112210d418e838d17fe2dcc123826914862e447b78a32990b32d4523838314b6348c0708c85195e295c6b287e31a3e03844f680a9014e02744d2860909de18dc31186270a0e142406481871e72051c51780eb022e28ec2a785af0f9e091c1348a33005a0a5288ec86f1ea5321605480a71909348e69183830c12296c6f1cdcb0c79348e1c18a5b0fd60e0c6b28d1f19f932d61c18a5b0fe632d405680a700d615d42bb84db0a05347e05680a90dee1c0c3be8a52996b0e0c52d80ad014e1fb42ba85770a0e138c30480ad015218dc37b870314a61df435e8622990b0e3c0a68cb5145d0e0e31680ad014e447468f86570706321452386090c6e141c3fd8574990b27b405680ab013a26942888cb30c7e3d5c42e86150c2620fc44a87c103663ac469188548707195c52b8de307061af465f8a53190a299a68fc62d1a3e44763d980ad014e02343ea87dd2026291a68fc70314a60224045808d0e1a293c05486f7015a1df430486570dc6299c35e87150e2e27b404e89a50c46138c68f8625110606142da82f917222dcc42087c30632224a6f1ca570706294c3818a570706294c32e862d111a02340448de287070e0c3ad4de38e86378a813c5f10ead378e0458089011a182431b8d1f09c610bc31186bf0d62293a642c70313da02744d28d9319ca3c64628882f105a21047948b928707230452180ad015232fc5338de30efa32141c14de38f6618b405680a7011a1af44118a5f0cae182431184e309de291c6f1856e870728ec3eb8f19118228dc521878713da02b4054809d134a1df437b8895112210d42238445106a239452f8905223a291c28886611b2a1f0479d902701c2091c1c18a32a02715d48098576a23b1ecc3168799015a029c046806b1bc615bc5b885029bc7378c29d511b88b2446c0c78b84a23721bc0388459074e0d841c283f107e608740c6823f053612f288cc401158118ce4308632a22f19b467a511595822bb46b18ae6a2270e246968386a223106420d8076a21f)) (q (ReplayFast.packedGroup 6 0x225421a916390d241445548e2d1d822a9c55583b31b3e0e128acc81b157122be4348865157a456455f88af0e5a1cbc391889d1ea62ac4238846722c31b248aecaa918262aaa8acc6f710d2456455b915d10022804556515d8dee21a48ac8ab7117a4574428515f906a340a8aec6090c0a2ab48adc6551965456637b88690c121ecc45e87f10f961f2428385e722b21c947a9832110b2181455686550c6d45664348865157a223437b86090c5a28d44338ab513f22ac43a281a322a21b244039157912a224434f831d0baa32b27d2c7871f4945564348865157a219c8a9c823156945464118ab8a29f2aa41a58aa6a29b16f42d0514b8ca61be43a85149839211e28a3c6bb0d62064c0b8514580e21bd28a1c0c502e145065558aa714de2aa489fc393086e3d5278dc06700223c6a89cc6d30d922c9289ac42f0d761ac40c985c30de944861328384a23f07fc1008195009a052a83ec19b086541563c3903ea0530c9c40d501588ea22727fdc6531a113fe639d8ff18a4a19127d2c5110fb21ef27bfc0670026005400889e49e9b14ec781c5730aea16fc2814edf86460af2763c04d057d3af602682bc9d63042c3244a4780ce291a72bc0670e7a39ac0098011211e00fc01e838c94371f6c50d4d1b86963e92378c39322711bbe37780730de133de42f8ff08a3b19bc28e402d804a00b2673c0392029333e01b8eb0999702847bf4cc993ae3af265fc6671d8d32c63f48e5699171e3c67349c1814a2702623c0391ff130061d79054977b0c946004a6b8bc62ef24eac21b13a9299e0628ffa94c7019c0098011002a265252fc0670026004400a89fa94b7322c50f49c9818a272250fc067002200540098a1e94a7019c6234a4780263b7a521cb5b1aba2c8251fc3a708ca0e1251dc34b17a928ce2268c2e945f032431549ed83b233224d2c8830ea60be486790b0918f1bf4249c6c30ea102a62378384813b040c1d5838880cf019c658408d803205c2045c70718cd01a617a82f10525019e67b806900ce22b45354089843608fa034ccbf00d101ae83e840c80d333dc531806714d622cc5218069073e447c51940698926299c88f8ccf19ee019c53588b3148620bc416882314be231c40c806b145e298c7818ccb011228cc40d879913da027403489a51106304c1fd8409147e234c5c882dd11fa236411f8361075628ec7a68a470092346c3f990e314b60344128862b0f4a0a52044c06b145e02a452989ed013a022c04489a5011a032406a86d3037218948648cbb1d9240a4527511f80d628bc53184931e06299c4638ccb0fea200c1de8a5b148e1e1c667888307f62f14886c4ef20970884671c62b01920d82667c0a90da6294a665c7d5118d31661308384949710dc67149e99d96188a286c491092e0c3c19940ad916602ae22f889c80d732fc0338a6b14ce01ac4568cf680d702a452986d30cd601ac089806714d602744d2808d14c6208c52f882f105a33dc40c88b31486344c37b81b9172225ac86d853d09de2ef434a8cf30c8a292a035c0ab148e1fcc66580ab148e044c3cc806a814f006c281406b815202b4053806b0f92313429186910a0615da055c0ad0156143462c8a328a1b27a467b806714d6332c53188b314860e840548a5303c2229c53386750a1a01147b7812d0152294c33a89ed013a269406786d31e9927a63f18ccb14c51436123850d0faa1f2a286c06714d6143451d8ccf0152294c4f48a470cea091c05680ab0fa61f2c28387f51466092412680450a9a152c2f684e7209604ac0f0911ea09727b404e89a501ce038c5ba450d8a1a298c12387f10f951436046808b01121434521824700ce29ac2328385074e3d4a286c9e9148e4434022827d00ce29ac82588730152294c33a8247022612140f0812b01c20e341c4843508de0f34248850d147d4436046808b011228cc7a9806714d6412c0548a53048e0ea41c2843508de119451f8a431eaa4482825c38f07460e84519904b1485333e1cd8cce80cf022c044808d00ce3d4a7fbc8c50daa32ea67fc84111260c646b0497181c2301a033c0a910da299c03580670dea33fc5218ff7082244d44118a5f07e22e1440c81510152294c0458089011a15e48868971149d44d60548a53011602240468435112a1bdc37e8a4f0d6a0fbc411881b14bd3fde054806b00ce21b437a8a6714a61b4c89a8a630cd228fc0548a5313da02744d288231ce6297c7a8881b1fee206289ec82d172544d667f8a43015a02ac45f8856a2671fc43e45123821e444a7fbc0a914a6022c044808d0dee1bf452789710d693cde17982f9092d3c7e2db85b10eb13c0e054866914a5389e3838f3692e316744b84d618f0e1efa6aec6531e05343610c823e9a071e1c3ed8bb899ff32fc0548485111a02b405588571a06230a4b8c08900ce25c400b82dd02e125c6045806912e205bc16f4caf8dfa0a425dec4df0a69295e0c184908d17262c65d415d802e05c208cc895036618ea054c0a91486230467b40a9997e299c0ae80a90ca219fc3448a4b148e18240dc8117023106e620486dd110504660ae80a90cfe292c32886091aba29ac65f8a671a06298c610868b02261d1c4f6809d134a2ef452b88d3172223ac48981b9195e07944498a5b062212541cf83951466046451d4a5793da027461088eb105e111452b88931c4e) (ReplayFast.packedGroup 6 0x2d8c1088ab50f12218c1a6885723220cb483142118c6e28d44d989f910d62af43698f971b0618944158829099632ec10888e2a327094c8bb87371562464c55a886b157a46562008286a327094c8bb873715621cec55786110dee1cb45598f85076e289c31b918515721e24431835106a6464651a89b313f2209c4128cbb118a132c35f8d82a30b094c726917784a607347a9832722b246445538253039a3d4c2388aa9069645dc8c98abca2ef094c0e68f5308e22aa48c88aa706964614555843508020f7c408917710c5464e4358ab522ee3a6a129cbad04a5464623b84751ea5436e1a58bc290fb094412a8228908f07e43c14253957a10d444d88b111662acc555825308e611dc4234253957a226c45888b310fa094c7a9487d95562acc21a847508e2211e5538aa90696100460983e10d7a1b0c0a8887c84a7171c44d88b3155622c45598abd111a10d41db8abb146a26cc4fc86690da6304c554846f154e2d8c8c88ab90372220c17c88291976238c5c8890712c2262c4b5919321b62174430860d1d920dc42c28253041a09544238816a1b723ec33486230c4a084400284e521b60342108ccf706e20dcc43180b1042223128c9c60b2192425c2c1880f19ee218a84bc6a50d3e06c484b519180ce2aac6098aa9146a26cc40d881905aa0b742bc859b0b1e166403b8999156205d4057860b050e1a9434f862305f206c40ac85b51e4d45568aa8aa8a3170ce442b518588d2119c7a9516b868a131a8b2c06722ca222c3768345098e1dd443c516580ce2fcc30191650966215a8b2c06717e6180c43a885700ce2fcc30188890f0a1e0420b8aa910d62ad41db8ab70f0e0cfc1a384ad21da2abc304915510f63d4c2f2869d0b8a159c402515597362a9a842c609173521d61db8abb0d3a1fcc556866d10d62ad4277887510f21fd4029885711160cfc25984ad0f021e1484290ed155e1a4c3048fc9028943b6393872b1ea5421637b80e10c823d7667d8aae90f3019c7ed86ec90eb019c3018bf311161f9e35e86e323091a76033885310a20d1430186ed17e6222a33ec7e71f050ede434869d0fe2455455c87cb0f920edc5df8abf0cfa21e443a88bd15661c0c5578ca10a5e192440d8325043a3d4c5ecc107011d21e634e87f110a2019c434869d0fe2455455c87c90bbe1f2c1db88191036214c26f85b9064a087417d8bbd0b3e3d4c047807722d61ad4005819d07e6219e0e480c68cfb21a434e87f122aa2ae44338aaf19423b3c43c867d10ea3d7243cc87910d2219c557915515721a743f887c90a5e0edc5df8abf0c92042c0838aa71c8e393c84248798d3a21a43f88867155e32848aa8ab90f960edc5df8abf1ea641441388aa91c5a2a9a433c8690d3a1fc48aa8ab90f920edc43386510cb2194c32a8a6f15662ab445e91650a4e18147a981ef0f05219e304869d0fe22f643e4469d90d21a74557915515720edc5df8abf10f2219455e8867156a26cc51a8ab719ca314421a86530e061b4c304878713f2218c6798cef110613ac87683fb07a22ac440c8aa922d60fca43cc869156622f443c8aad2307200487f487990d22acc43c91831ea6068c4348865157a1a74557865510ce2ad4277918b232233cc3648ab0a323219c4348ab510ca2af4417882d156e455455c83b7177e2afc34e8aaf1e3228d44d989f919e61af436e86b5197645ac4758aa9230f113c625518390d21a745578ab722aa2ae41db8bbf157e28043868e0b156121e64348ab722aa2ae41db8bbf157e1a745578f19117a28d44fc830922ca1c3438b88eb1036019c4348ab122aa2ae44328abd146a26cc4338ab5059e20b44178819197616540ba80768d3b21a455b869d10f121f635a8ab08d3b21a48aa8ab910320edc34086450a421494434880122aa2ae45df88671036460c4d091870d3a21f445e8ab323223d4c16d8325063e2aa415b80b6a32321a44328abd076e19248aa8ab90216041c72382dd2281461e1db86810c8a1484292864910d2455455c810101fa3d4c16c8e46a307019c43491551572206c4338ab510ca2af4417882d076e1a0432285210a4a19244008787146a26cc4fc887710a2214c300831f05f6167c03b8f5302ea05840858107039232ec0058aa71c8e0fcc1028aa91d922e6a43cd183230e21e443a918b231f21448c6c5dd1eb5462e43491552313206455c518790d2455455c83b723014616311860b1561460e434915515720edc33e91818c8a29ac40c5175889a2a9a8b1c44d06960de245fc0f9011d22be05b8aa890f7072c0e68386876f21a48aa8ab91032206c8ba85e522c63d4c0e588bf115e2a9c1c3887b07660edc429917985f60d22457c86922f22afc37b88af210b38b455448af90d2455455c88190bca458c7a981c722ea219455e88af210922fe4349155157220642f291631ea6072c8ba9179157e1bdc43b88bf070e2aac1488aa6a2c721a48ba9179157e1bdc8aa9163157145fe3b48856a2fb0994651517b817e05628bcc8ad22ea22728bbc6090c162abc3998ab0a2eb073443491551572206440d85e5064e3d4a8b9c263057545c6083816b018d45be13887ca915f21a44328abd0da62acc36488af15621c7c557516d839a1f2c3e485e714a545ae0b7816d0b3616747a9899905b2206a8b4c30507e1459e10982c8a2cb21a4457889b157e))) (q (q (ReplayFast.packedGroup 6 0x342a697c6611a5d47261da8ea8984b22c46124ead80ce00547564d6f80ce1cdc39c8d6ea38f406442f8374a38b2b2c1288b34a223019c88851c3833e10c28e0c6090cba18943a98f3902fe04540f180d111f224427cec7511f3a3eea8dfc6450c9e1a0c0864f3d80ce005479e51bd8d762f9435891bb832621d26fcc1cd1bf146e667b88e2a36f196c65951b596862bdc5938b471b0e29fa8d9c0670026004400a897ea35b10dc1ca8d30a3570c9c16f501984a240628ccc5e309be167a8c9c6e50d69462600d859905c14566033859500ee450e3728ddf82c21ad25ebc7f717ad370e084838c992f1afc3058dc290eb070c8a147e7876e2aec51a89b313f210d41088abf0aa6171c3f3886b156a325c2f285e310ea2abc32786450ca2377c55c859b1562182c44988950dfa1c4c559867b0cfe2ab453784ef0c461b2c8ac87d3156e1e1c420912f05ee3ee28acc0e1086a091c1c08aa707360dda6efc553192e17942f18875155e193c07083b71576084455f8435220e2adc3e987c9048e0e043fa8aa71cea0dda43ac553192e178c3f3886b156a171c1db8abb04222afc21a8a35136627e460e86571562166c55c9107112620f444a8c51156e1c5c55987d30f922dcc45b8875048e1f543fa8aab1cee2094545905d1ede2e4264bc7e70aa6084455f843522b22ac464b85e710321ac455c86e3220e2acc55b8c510a622aba64bc211157e10d464b8ab7220e462264bc7e7192e2abc30483b71576195c8ac8ab110d62ad41088abf086a392c55684ef112a188c37b8dde992f019c8ac8ab10fce21ac55a8553012e0edc55d8211157e10d439886b1192e1aec4448b9907de207c55c91070f122adc72587c90bd22ab4426912f04420c1a8acc55304222afc21a8c1d112a2abc37e881915662ae48838ab7220314c42fe91008fcf0edc1088abf086a2af444a86f70aa628d44d987e7157220642cd85e31562307437e8aaf15661914328867b0cfe2ab44388a6f0c160a1c8648799019e045c17c8fca8fcf0edc1088abf086a154c8838ab70fce2ac460e8aaf1942454e3f588708fcf2af48a983b704222afc21a9107156e225437b85530fd61f2465085270a5a178c2ef8aaf1b161ac442891ad0952230a2a9d1592356084455f87e7076e10d48ac88950dfa2ac437b887123322abc3a385530392071432786bb0d6a29ac26f85bd0dea168464f819d103645c44cc82dd04362aa43d887ef016d456603387e723322abc1db8abb0aa62ab43368211157e10d44358ab509de4564311862b112a182c06486f71562464c7a981c9038a46bc8b8864f0d7616f45cc84df0b4246c67718998a3271f9c1088abf076e2aec21a886b156a154c5569159112a1c243f184ef0cda188c315861f0c1a183c7728a35136627e4184832716e6206c4648ab9044a441c54590d5156d45664358ab50fce084455f8435146a26cc4fc86bd0d7e2ac48d78f5306120c9c8ac881b1d962ae4449883b112a1c245b947e78fce2ac45598553155a084455f8435076e2aec8c9886b0dc62ad48d78f5314a60c9c191881b1572441c55b87d3116e141c42b85eb1aa546be0e6840ea3270edc1088abf086a225437b88710fce2ac45598553235607240e291930d6a193c8d68aaea3570edc1088abf086a21c47a98a53064e206c55c9107156e46a63f587caa327019c04a81c50d761ad453584df0dca327c37087eb0b4201dc3d8881b05aa27523f3cab3076e2aec2a98aad0cda084455f8435146a26cc4fc8c1d0c16309c4498895155e1bdc38991af1ea6464c0e481bf0cfe193c53785070fce2af443890c9050e045c8d48799019e0be45b9806523551f9e1db8abb0cda21ac55a84ef1aa61f9c2f588b70f01354e33687e31aa546be1088abf076e2aec21a88950e26309c3058c1d0aa62ab43368a35136627e4184832716e646a455e886b156a13bc31186cb1f7245664139158a353182c8648287022e0be48d1c1851721154e2a98aaf23322acc1088abf086a307455883b7235a46a40e28f5314a60c9c8d7887104222afc21a91a322b146be1088abf086a206c55c9107156e1fb43e551a9a3521ad28d6c067076e2aec32b8211157e10d460e8ab1146a26cc4fc86bd0dca1b8c3708cf300ee2af443882e511261e646138895110616d438b905b1976019447591ab931220f441851a984222afc8d3c435234b1bdc44a51a3a20e2adc8d0c7f3233f18148cec8b710a1466e0b383f6a333084455f9191886a31425b1c2d51035154e8c891990d0629bc8c8867b1ea607340e4864f192a14a42a9855d156e084455f8435220e2ae41db8abb16c62acc8cd886b0f62206c4ea845d118621428cdc435076e21c4428885511720cb43a68aaaa32346647a981cd232146661088abf086a0ca41938f17156e441c8ac51978fae2ada8c9cf5321da46460e4864898eb040c63a51858e4e3fc28bbc83515713af64018ebc96c70e841cd8aab08c62a9a408c39b154d103e0e286b484a723046d7421184a645dc39b8ab1230a2ae439d8aaf0c220edc3968a2715661bdc21a89b313f218ec108848508ca117c5538aa901de0d2c7c288631d6e1e5c4078811119e1a7c1ef89470da6103a108c2530dee45dc39d8aaf0e6e2ac430883b715761cb451386370c76461455c8ab30bc2226421a8aab23262aa42378aa701de) (ReplayFast.packedGroup 6 0x288c35b9325802a00447318f7e944700540088a230a054c8e5838b3514022c5a98ed31706464c746908095085e2e5c35c931d0d624c8c23d93190ace0c8c04c931726264c0c42b8803116e1d0c325837d10ea01c40c8823f06c21f9a991c09508ce2264046c88b10da10ac0c8808d0a054c76217931d0d614c8611082b4a607030c981531f869618245ea531d86464c5c42b843511324bda98dc66d16194c6628085050032288a98bc5650b7e141298ac5bf10ad10c6039807508614c4e2aa84db0a014be61198306a5b3208c5a44b97a5b2006c97c8b970f5a4c4c009816d039a1acc6b485950ff613f2989c32926230b5c10f530d88e211cc0094b97a5f24b6400d84e3085e14042aa86b1039a004c13681cd002611c416b8a53086a35245cb930ca5d335ac97452f98f52006c281842f00e64be2987c8c110ad4c366b587d525d31e9c9748b46a5f34be4985c1cd038a1aca97cc01725f14c2623b847500254c1e575930595c6208c5735303831e05c2980cb67161e2c7c32d8b38a5ff02dc5754ce196462d3c6708b12a5b31ea496c52fd829605340ca80dca38b471454c52fb8c122b7296cd2d9012e10bc00b801b0a0601cc97cc1710d711ade39b86b6a5ef1bdc97ac89525bd4bce5a08b19167e2c24978c51119154bbe9778b53220e2d32977c89322a24b9a976cb5116864bae4118b56a5d335ac44987a725cf2d0441a8b3ea5cb22c43bd52d980364b64971c8010ff2140296cc7a925b14b865ad92c716794b6600d84e30faa140c217850100ea16fc3f9880325b14b7e71f8b5aa5b335246b58099086a1ae435883ef0dee1c8439b92d9043e088444a92daa5bb1e9c5a252db8f4e2d1a96cc27908b24b0496a52d790462d0a96ac34925a7230c42b52d196b62c843818b3aa5874b0c58c52cf966a1c0c58d4d6b9ad62d043c78b3ea59b2d6c5a992cb99be2d32964cb2321ea2cf2963c6d30c454b1658f870316712d865b08b42a5871c0c59952c190da1f9a95fc6d316654af63d485029fff107c03b4ed19ffe218c2298ed0a5772ddc1b852b9a49e423c53180111efe4014756898f129a258c01887d71106309c6f68cff256f20b495ac2f917254ace03b92b18b2a2062957d11123354ab60e481c307f14aae0e180c50221211e4608846a5531f5c6b052a78cd2195c59e871f16454a96224844b16e54a8e1dc8360a543093c41c87bea53f1cac393924f8026493a7f0c8c11fc14a7623084c4a5370d1c3fa82bca53321b455f529790ae214418f82fb0ffa0d2294accf30c46182c58a529389ea15c4948c5b909c145ce1179172a51f21bc5664c8d8c0a3232946c6110df2197431b47ef8f921f4c3f78272a51708dc1b052898fde1f2a0abc15302ad4a1e1948272a5071cf494152859cb62b52941c73b148d4a063948baca4ff0be4858527da3f22c7293dc0fb079949e60e383f91bf20bfc170526384e20e34931864304d949de1c087d2a4eb05b45315273920e0562938c10307620e2a937c9330a1949b6132838ca4d70cec15a5265a4921cf49324e6b802a14ac7354bd784d22f5a934c47701fe0e2a933c52f00814996924873b0021498e1c68dc324ae00f2930c6710cda29da92fc53108d611b450f525d83c22cf292dc7ef0f9d4966085846307194916298846308c2491292bc52f0fa5495622c83f2a4a72fcc44552518ec61d8442b524f802200544f7524d89ca2312925c2ef06620a626edc1db1bb54926084864ea48f118c52983a708c23c6c1c45245802648e2921c32d10ad49064118af6a47f2474471523d90462cfa91dc3a91b3948e629785310022010291bc0150022004c00e523584e23bfc3275233816203da918c58b0bd216fc2704423884607f2779cc1307c21af477950e18a9643842a7522f87f60d82916c3a9224148ae5848b112453208c586522787460114094522590462a8a69ec3a31a79488e3e5827114b548862ef85329cd739ac327521f86c205140cb81fea43b014c0a581450ef21a3a8acc72522b1486e19e8854a13f20f484f4fc5a0be3f1290cc3b118ad485e234889c9a2b197438186d31106345462852158d1202740818ea91c5631c452952138d921a92908c84b060d483e211842100ed48361238251013a2b32905c6b50d62059c904c59500ed481e22187b91125481620e8df4a407480453a839514e148061d0839b158547fe54183a115f540263c290090ef5452e35f914aa3fb0f9c1f1835106a610142018b8ca3f7100421e8c130922123c36686cf22562e4482351f990462c628fbc6cf17250b6616c8012a3eb1f4c3e587ed0a6547ce424877ea3e310542098076a3df1fb452d51ed883e107403b51eb90462c828f4c8231639479e22c8384a3cb2a541cf8af0a3c714443868b04a3c3224c6138caca2570be489542ef85ea0bba8efc391069a092482651dda3b62a6c3ef8b3ea3b71f5c3f28a9c80cf2d143f28aa28017019c0054f2f80ce3cba77fc0671dfd3c060338f008027019c009401180ce004200ac067002939ae0338e6a8ddb019c3764bf380ce2fca5ccc0671731013e033804e80a3019c028407780ce01da8ecc2f920f1475e1db8abb10de2d0a8eac60d0c1e2dda8e9c06707e20fcc16a816700ed47463f991cf8a4e1f328e6c067148e004400a801300821f328e5cc870f92149c5294d0b876a)) (q (ReplayFast.packedGroup 6 0x31401e4f079e0e2bb2670cb55169e1e3c67053fb95d61b4c57053f99e124b829fbcae5087a2be29fac44315b14fce9628b58a7e34a5c40d53ef859e4fb619b8306a75f0d2c1cc93aea7d70b6410f401f807a00fc00f53e995c21c0c56e53e794be46cc760924ea7cb166c39086b09ad31ad435c87371ad14f8e02d8b06a7c333e45415363a6c62c7c32c8a84a7bf1ce49eec0dd11494f6e9ae83df086e2aaa476c19111d94f661e28144a7af144480c53d595ba2b1c57884371f254b1e80292c71efd4f4e135838ca7a301c40b2809105bd4f3e7498a50a79b281456953cb8da62c5a9e4c4bf09860f046db523fa47e08a29e3c627030e188a9e2c34b15a54f0e0778ce6a77f2c7c9df8ad2a783182471040c1818200f29dfd02b15094ef63698b34a7770c943e953b995c62e0c56653b795ca38b456753b5859e206a9d9c16b011d4ec656c844315814ebe2268ba2a75b0b6440d53498b762062046d34901194c767c08595012a4eac35a81cb0e4a031c98e92d4a75705840b5931d00ed49ee1c6838524f600f298ecee3011d3fde5908b4d19662c4227fc43715a912be1c38385007a09ac78d408d89fe326c98e85010ace159421786b9038e3fdc45b87851116023443684af22c93fde27f85011fee200c43688aea75329a44f38a29168e2bb45ac8b4f154a2b5c1a582510732218c3d3860d19a635841b8822511921764952538b838e4c0a2aac86d016d13fe7fb938b0aaa13fc2b287f319361c9439092df1ad2140c35c80730dee4e0c9d093a5a5ea4b749c4939f90464b06960889089ff3fdc9c585551936037427f8073273e4e929d3ca790cc229da9d2c6f727474e5496f53a1867e4c3a9cfc7211ad21c949cf88050d7221d49369382a73f1ae443a9383273b09c41c64555a7163fdc06e85010ace15542b287f310064e7437b938ca73b326c281842f0d7201cc03a8e4110ea071c00b864b0e86026413a92d507164e6e1d388aea71b4e3496f53998c4e182458c9391a3d22c82335cb390cd62a129c6d38d272222529cbcadb0ce62b829cad2f527224e4e575844d15a94e4672d844d26094e3e2b385650ef54e365758b4d16a62b5441a8b82a717326c98e538995c610f457b537f95d610f457f52dd95ce10f457d4ff781ba2e7428085670aca4dfc7fb855526f2200c06e92dd116622947319387867e215a731c7370e72398a9c1c01102e14dfe39188b126ef326c3bd52dda67241dc2719376a0ef2bac5ab8aa315aa2bfc1cc843726b53fde3a780dd173a037499c87d50a02200c2b3855526f235ac2718c9b0a0610bc83b86b10d7201cc2d3872302e221d4057838d048e4ddc5a289e3144a299459d8b4d16ae2a8c59092dd1b024d5411382250a2a3fda9bbd37710462d0c58c92bf26a94dde6be9357a16e2cda99cc7f30a0145069ac8883104635f235bd141156503763d480dd0d6e170c997c8010a094bde39085e881bb1ea406e52e9864e0c8c183488588e21cdc00a40dda6ee137444286b726ae2e6406e912385aa207a06ed357110a1adc5cc86e90dc6170c28288030fe615a42b3931726ee136c26e84e325ee4d4420e937f0faa4ba499784810036006423681ff10da037499c83cd22454ba621a832706464ba418353578d6e170c28287f3110a4ddc26e84db262e4dfc21a84e30faa4d5c89a86bb0dca05b41f783eb00ee2e3c9c192e984424ba29c2cb2326c633ca9c1d2111ae24e062f48014a6af22149bb84dd09b64c5c9bf8b7126ad4dfe2388473002a1cdc2f4537d8ffa200c27f52f7839a4bda9bdd33111254cbe997848103920734326532f88da19143988013265d4de63998644a6ef1adc9bac7a919354dce1e484c6910b1ea444253558c124d529b8c39917454d4e00c859d26a54dbe3728076a6db1824590536b954e4cc45c153698caa33ca9a7c097269d4d9e56e80eb14e54d965ae84a5816e4bec31144a3894612943c153638ce2195c53c53558cae188a442c8850d6e4d549b0c6a910314d7e0e481c5018e023a9aec40115554d6e5758ad5169a3dcc551535995c6304c57b534f8132120a9a6caeb15aa2bfc5a68a051545398e7bf80150026004473152f7812e07146b486ba910b1adc2179317193600649a692f70d764d3c0e68b99110a11fc9a8c3451a412216191888510ad4bde35b8c9b262e10bc21a935125ee4d529abc6f7086a4bd29aac6b7193610bc00c9353a69a1aea9a8c019269a1aec9a7c1cd11321cdc6b88014a69b064c0e281708d6f1ea435b51a5802246929a5ce1900211ade35b9349885e206235bc7a90d6d46968d289eea6672ea499986b0a68f00442f28cb4a68b2d4c56a8b4d1ac62a8a9a1c6091a4544565729115151d4d065ae8721267f195c91b533d90ea1aca7c9cac71f262a5299dcf3313554ce60a3837d029d4cde57d910715f14cd604c8478a66735a426e8092a66345dc55b532f8e620054996c0111c8d4cae78d81090a560102994d23d16914c9e26d8532a64b0314087530b96a64b0641a8b4c972f15942df86068d6f4b045cb86b7261610d497b931d885e1ac2985c42f26162e1c99246b78d6e10bc21a84710d624b0497b4a2396b22d448838b4a8d6f10bc9859317172e4c7435b8a2308fe22e4690849b1115288e217930b170e288c35c46b7885e4c2c21a86b725ee1ac235bc42f170e) (q (ReplayFast.packedGroup 6 0x51163d485050fe6407a9f6cb231e12348a9e0c891112a20d4a19501f811a13743d6886d10321bdc9ee47ad811a137435c816710321eb439987231f021cdc00a8b970f521bdc26d80dd09c64ccc80f93ed0fe61fd402987d3064a09c4955942d0d1e0fc4438835d07f6051c9ab92eb10462c8456a93c1150d4fb63d486f709c61f546b58b5d243e08849f684f5288a513659086091fed5116a168e51104651229f6c077059a0ce4183911110e14af61908306a2a70b349f647ad811a137440c8f810d721bdc06e92bd10961eb43f5944507da454c20888c30e4200541958271289951163d687f30fd6136c00d80dd07e2141403a93bb05c14e7e569844315f94d0e57b829115994b36421898b11951eb642581670dee037427187d50f5a0fb43d492ed10e2444420884f51186511438f801528920cac9a1824710464b329a0c26506551eb606e87ad28a24b7c3d692ed07e21eb437b934109ea2014a2988c30e3e51249cf9343967e2c249a18b18a8a71bdc4608c7b03a250bc9cf9452a8ab19b4583545396a62cdc98d86d30ea54d0637b84e300ee0b3400a87310e424d0487354518f5a21c2a24cb0d16922c7498d8d08a62b208c440931b0c551eb627187ad09ee13e4a228077002a0b3490852bd811a137440c86b902ce3e0426d80dd262a1fd4a2492bd2222106420885bf263a513e42b83210fa55136a2692de96d32da41ca83991521513697a92f115fe0a4456a531d802a0d2499c52bd87e24c7418f92bca63b006c98e82e0a8931ea4438531d802a4ce417d83f0a62b023426e86b91f0220643d4816701ba4c7498a84f500ee44441f882cd05f64ce400a531581ba2014a248015067a4af41f893152221512e41192bea893138ca22537d859a0fc299cc5e110ad4c7604684dd10321ea4977c6f725de2afa971cafb05222b4295ec2cd262a01da731c8ad1aed0236971808c9ad3454455a456990722e4a2b2c7c110ba46da046c08d1ad251242b2937d0b76511a2b2d44901ba02346b492bd263a1ea499c8569100a1594731531d9a921abc9ef4e63a88e16ec8f6931d1cc6266298ed4470d5e0fe416a82db00ee10540cd8999263a4d1aa24cd69011a037440c85bb23a5511e35c83ed103d398e39c816f216a4d1a6b4ce630dee4ce46b4856927bb2afc76ad3311121398e99c8d69011a3b543d4856901ba1f54a2082d107e2107418292df25de398c1239438a5df50bc7d4d1511579398e6b592df25de223c3df8ab6855f09841c282af043d35a676a87a9011a03746b4816d1cc6200c7d48b8700260b5c12f833d0655398e0468ed50f524ce42b480dd100a15949ee8b9d1ad2059c73182d707e24ccc21980750a054cce45993869dab4ce404693330dee3b5465a8995139a511c6e289eea88f02343d480dd26663b5465a8091173a398aa22c6f70e621c84a01d30128064fe2a21c88f0f85510635886b50b76059c03b543f95a2110c57d52bd8d6216ec95e543d8dee493c847829114bd4ce63d49338a877179c3e9543985a2087aa1bc8c11c2550d668b9422a8672be42218acea8472c2c5778cc315894f7e16e83f8a5e3396c22192c795ee208c57d4569a6ea15a42b387a90a0127765ad8b4d16422d4c9788b108ad31ea428088010f5214043f987a90a06169c046886d0a020374a118cb509c61f544ee8803258e35242b493df0d623e0437b873100260b5c1f883fb25be50bc9cf9356a85f4b9c44853df90da138c65a85030b4e4b1c6a492df16ba1ac437b90e69a53004c988832110ad09ae009826b262115a63d480dd011a508c3ea84e310da32d428185a713ba140440192c71a9235ac2b49313170e4f7c9bc801305ae0fc4358921f044234a290fc7a7285934a6208942d0dee0fec0098b5d262209ac088835d06ae487c9ab882315aa2c846948a86a85b2d745a28b19257e33ca963c9f1130a2654048898f0062258c4f28093011e27cc3c386690da64b1c3d3860d0c1e00b48afc62b030a220a4eec7a9011a21b498b85012846138c3ea940f10064b9440c89dd1ad632d411087a7285d2776271808d284621b43d485030b4e1404401931710324b94a16940f196a1f54a1792df0d621c848af89dd1399457e009931104d6457c3048d6b25da457c32b87a7278e30849a280251046396c7df8a5d169220bc6c8943199fe2e4a8afcb1b152a2c748af8ac6a85f35ac4e98a55167e2a6c5a3898f16322d049cc92e7040a224481f8717016a4a846738c8aa85b05b439286b2a857195c58d539996862c6432b9398a6234c4400954299616198458d542795a62bf42218a22a84b2bec568844309214b9639192e4a8471ea42175421a5ce4ee2a0fc2710709507655b8a8b17722a9a99ed33d0c910236971808ca7974f2c59053bda77a2d32046c7a90119506e2838c8aa8334d5456e5417a6aa2bc2a0acb07162e2cd468b8b36a6bb4d74554541381fe3c6aa08d3551641503e38f86b0a81b34d4555540b81d63a8aa04cb55169e2a945898ad716461e3c9eb540783662dca4bdc8350f1e322c66f889100720c642eb81b711ca25ec38c93a780b62ab2099c38502660e327f4d3a71fd21994581540595b610f45775403a602439e44893ff106a2d3458d90e716694ffe5a98b1d21ce2cda9abd35716a54b7644a93ff25b950065238f1b07154ffe41a93f6a7fb) (ReplayFast.packedGroup 6 0x441c41a897b112201e44ae8a6494473f6c03b495d8f1e337c64588171056175c189871912ba24b2470c5370ff61ff45bd886f212610d46708fcf13be28845308b4b16ae2d4457e8a23163e111c2228f1903722382670c7d5281233841238fde9f9f1f549bd8fcf1fbe091c9038b4d16922be4a148b1b105620a40dc8609088e11146108cc8a40f337c58e9449111e4cba7efc385071a0f3409e813919ad3f3e9bd90e72866223c9ee932f286a2c345688afb240e016a5bdc86f0a6e1ad40b687fb281e29ac5d487fd0faa193c322867f079a04343d58b7b048e0e141f7846b19e3087c78d859700792dee55f8ab919be2ada3fcc16f170914de37086e500ee1ff429b87f90ebb21bc98b8345118247c49c684c319e207c480783f1264a0b4417e875d07191fe643786e10dca01dc3fd87fd16f619145358dfd0f561fe25bdc6e10dca01dc1a288c123e23f7c3b8867f08b24dca29bc6e10dca01dc17286bd0e8e1fec3fe87d50a6e278c5128a65169a2d4c5518b5716b62c4457f878f106a4b0433689dd0c5a322c9508fab220e142c2878c47088e23247868fb9019a189229bc7d5011a1ff43fd86e10dca01dc3cc8b7b10de2abc7e785070a6e14e400d809904ea4c5c9b2838d01c20e0c8eb4fcf8d7a2abc44183fb262e3f3a9b2cab928124cc49bd943528653f3e80783f102de1ab40b682fd09c20fc416882cd0eba27344ca8093133a261493d878f0a2240648474b7b90de1fec37086e500ee1af45bd8a6b1f9e4c5e21a9093a6f62afa7e7cdfd1baa220a6fec6bb02de0b4416680410a5612925bdc6e10dca01dc3fe808d0c8a193c3b7876d0cfe2dec0e48d7109023c6c08483810f5650e45be803c96f70f3435e900f02de1ab4533838509c200f465b8dcc8f532d2c6458b508acf483c18344a5802a05b435d408d8f5202342e180dd0fe614120b8c6450cfe354206ec17110ca0234252817101ba2dec2b347ada6aa2c6a2b3c7a9011a170c25281710f5a1b8c7e785050ace191435e850510064d923d6c7a9085e02342e18503094a05c435d816d1732107498b8fcf01ba424c1f84171811a170c3d68170914722c44514171811a170c3d48503094a44d4372842f0d7600642828567262e3f3c35e84e31bfa05c432281bb0f06206446093c125d937f604685c30f52141440193f9085e140c25291350dca01dc891801b1f9e1af406e84e3280644441f882fd0eba37f2a08c3ab0709500e6b49374a7f302342e187a9094a14142b38fcf0c891d763ae82749c87390c78353d980a64f627efc6e50ee21dbc7ef8076a7bb2a5458d8b1d158e094460b53c1a6ea50646099416a7534e0458e53a59d5a4d5491b52dd830a32ea6fec6bb02da4b749718dfd00294e36460834523e2130c25f81f907914e069aa8b50a65f305c3e1851116194b8e2fe92f6a5bb213419c9380a57b1e1c02d44ff89fe2baa8c5d39b1665439e9e092e2a1270b349c04bb7808200f432647f9868a47c418344a5894a02342e187ad8ff24cba3afcae118262bd23aec325257912969ee875f01ba0234355875d17321eb42529395172e0ce437186e909b61bdc2e186bd0faa1ea428285670fe6200c5db90e721262d62873cd6b0dee138c873886d1da9439e37b8b3d254e2c043118d130c1e2a245b793a8976f22e45f984c3097e394c09c864a972f10745db44a58ebe02343ae86e317321aac2e186bd01ba12923afc08d0eba1b8c5cc87ad0e6e1ce44538b9723160052252cb5d09c61ea42828803201e21b4252475d811a170c3ae86f5033e06649ee87ad0d561bdc06e875f0e661cd43d4850525be1fcc1f992dd274935f63368b0a8ebf02342e1875d0dea067c9ee87ad0d561bdc35e80dd09c61d7c39b8739172e005499987a926ea50b41f98d7c8ebf2d7427193f90ebe14143f990e68ebf138c27b87eb28051d7604685c30dca01dc3ae875f0f5a462c9c653dd96e21eb29b2c4e310da4d929c2d38516b14dd6a088b568f5b4dd4046c08d09ba1eb435853a3a5864e6e4118b36a72b1cc439a8014a71b1c843928014a6af48a4584531d8da62b2a8a9c6d3166d398e1f8831f097d39068f8915300ed200619f84c28f5b023426e8e630f5a20043fc80190a0a01cc72086b8a5df208c5714e638f5a21943d687f10ff2023426e88191f02398c43492ee9cc71cdc7318014a633195432c8a768f5b023426e87ad0d61487e1a383af097947ce411937e99af47cc3be47ad811a137400c87ad19ae1ae47c0881913b2222c3d4886d26321bdc45387f327b9335e98e87230e6e2e5c04684dd1f02005439988190f5a006435c8e4102ea01cc26484e30faa4ccc3d485050fe6200c6b5921f285a00946be8aeb144a29945ab8aa316762c84a088227044a1b4465d8cd7118935f64118d7d26ad4c7606e808d0f5a13747c088190d7200644ec8e41031a1ea496e807109b64e343fa92df272a230c98e8099172e513a9cac6f70e4200547bc9394a71b1bdc9d292dea5bb1bdc9d1907b25ba1fcc40188af074e4e3296ed07b25ba1fd496f939b27294e8e460872109860cfc00a52dd900a0d1c25e83af2745424e96e8890a03f2d2c587888794022c7a3d6c7ad01ba2e74046944500ea13743d687a9262e20647c084db0036037480f87f5212651443e98321110e215aa28c417110e4c72849d0930fa5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x519e71884aea8cb03ec01e546381b20d828a2c7910f79369e327855d0c9134ce33085111a66369a29bc53722894e7e4238a888a6f21bc29b5311811e27ec04883a7280131ae0b286b48a6f14dc55d497b91aa25bc98845378a6e25ec70587fb0ffa1f546355175836a4e7a635cc6b155245d455b881b28c22ab43f38aaf0a220e340708382a8c308748115175956e2a2c73a914f22ea2e8c553545f91de51563c9901c98d731ac55480b70e3e20642ce8a6b28a74924327810b289f4eb401e53bf874629ba7ccc24f1f3131ae9df8c6b15c94efe73a80b70e3e2064535864f01c23a8c5534c6ba29e39d431689ff147a2a3c56082511746426c1ba845301c231ac41f881911ca167453589050c962fec32793ad0e3e25fc34a80af022603d2635c0e1112231ac3e1539f835604aa988c54b0a9a16b42f9521d848e0e124bdc86f12f50f4e201840507a63b6474f5093951e0e64560497b8faa14dc3fe87fb157e1a5c51a8aa915722adc05b874712f53d768f892549c774e7c5ac4b79a8be2c423d5c5a119690f163fd87fd0a6e51543d5886f078a11c4237847304f24f5c7a990930e6e2de410f43c5811a1f5445287370e720f1471d8013262235dc16b8dcd11660fe40b384329c771cdc39985390e72487471d88b31aee4d1ca294e3b87f61c8c39993010e6e1bdc219807302ce066c0cb83f90d720b842d08325003238ec1c680e11eb938ee37b8e3b27b24efca248ab726025184a278f8f279548761f883f305c205bc3578d2989c202421e2c7230e661cdc29c87390dee01d4807860702de374c35784e113320b4410f93dd04d634a41f88247078a38ec90e83fb277e512455b878f0f825186a288aaf11061444a2fc6d3160d4f5e9a38ba8a127424c00a908f14c63cf478d89cd133a01043c78be527ae0072a2ec33f0655516623884731ea5424e8498b86a8ab14dc4379455240e51644598e1f0fce515aa2cd2071aee516ca2c8e1f08be2294355873907f2004c1705459a8b6515c9869458a8b71cdc44d54599aee0b841fb86ab1135515e1f986ab1149515613f8fdea8a700544cc545196221444590544f91062d345518b1115aa1e3c80c54478bee215a29bc86b0a6d5116236846b002550f681481cd26e523860b788e1175150e629084e0a86b481c6a354299d2a29d2a0cc6b50d62059c2c88076a82f05bc5d4900f07e61aec903819f282b16f437a540982da500e807938ca7f3481c8d253dd88263734a1c538d80160fca8d2c7810ad61dfa29bc537228b21bc55f4537a28a14dc3fd87fd0dee414440d82d505ba09d48d287250e6a37e4980944d07f6414470588830d7a511c9598595082a181c96a51a59c16414440d82dd05aa005478d91a510324acc21a86af07e60e3420a943ca28b45144378abaa6f7067c1fb537380223ab28a2c86f22894d963048d2ea28b14dc8288e0b0ff645149b28b6726de05b435a8b63240d4dbe0098015002248dc330899ca6cb4d940b686b50d76165455e86bd11060fec3f391d2a6cb298c0098015002248dc4ce860919661c0c802881b265f0b54992d20724154c5e1c689f6a58314d43225297a052375a903c6e126dd45a633f8846a28b1fec4d28fcf9c164144090816d0d7629ac322864f02021a5276ad1690479269670589a5205204840e4881916f729ac32749a5a0a204840b69193201e4aca090c0151e36048229bc9a50ff62c4c3fe8b550a6e2d645a786f7254e2dec5918f0919652dee5a787d5154a1e3c5ac92a725422d6c51489e714d21bdc1e7871f167a364c36b86d311061d4c41590b103b24762400c45b1001269629b86f710de3b524aec82b1719234644a8891063a4f3c50e89db16a62c3459b86d313491ea642088ea866b23ac49783348a6f1fec3ea853712ba21bc55f88d10a6e1fec3fe87d516f62d2c5508b511ac62b4c22c8b5116961ea466f8cf18a0e091c32292710d292dee46885370ff61ff404687d516f61ac45358cf10c8a193c081869499e31f5429b87fb0ffa4d1404688d116f61ad43588a6b17521914327869502761eac09e8cf120f60fec44193bd0da63f3a678c16d08b60fbc13c8cf0a127165c0494ce18b2e00525bdcb7b08b23aac34a8ce10c893f7e03a914496f71af46a3934511064dec21a83fb07e6064c37a80750b4e2dea6a3c66928a92dee21a86bd11060fec1f88a0907e605b4356816f1a8e373498885c7156e3f3c55c84350d7a220c1fd83f1058220d43c78c8b19be224440b80390a0e0c6438484d316f6193a7e7ca99166e358c5654d4785c202442708ce18a0e2adc6458ab891a31f543fd853711a225764378abf21262adc4ae8b5127e637124aecab7155e2574447883528912576672941491a314dc3fd87fd0faa3384358857914d621bc1e7864f0c8a194434a8103157e4deca19934521ce223c0db943f0f1e508c6458cdf102e00e4287850b238a0c6410682ed058e302c496808712ba2342670c53710de2afc4618ce1086a4dea670ce1f07e60fc40c986f50b824a5a5bdcc0b1a8e1a5c1f983f10d5a0b042708817007a1614102896711aa00244aed0e31471238635d85bd22221d761f983f7064e0b8229bc5370ff61ff4470895d286e180c35a81670eba01da4aec5370ff61f54437940f0af218b43a383cf0d2e257455f497b92f6441a4aecab9156e) (ReplayFast.packedGroup 6 0x2d405780050a321f0414281251102189432894a915ba29e4a55920700ee07d466b54ab85aa3b8c5c7801ca95319142928521275a0102a53c595294b1b842e2544f8146028421a843d092e28f41fd83f11b7e0fcc16a816f240e44dc4b14a578812295c4414d43946a2af43ea87871a864fae01c80370f81350e34b8747105e3c746138787105a33fc5f386f71dee527c86781b5155e521473b93810f0e521433d8aab27d6350c3e053eb892a2a9c1428e9514de468e338812a9e3b1e1c4168cff17ce223c0db8d610f7a00dc2eb8ef7a93e23d2146c6f70a6e0d544028b3f15360a344a58dc30aaa2b8a6e1c95305aa10745c79129131e261e6df8e0b20a20fdc0e2801292a72e64905494b8dc622dc302888b234a1dec0cb86890d6a1ac40dd859517e607ea146cb4510e2285452a89d30faa252c42e8dc3051a2ccc95f87070e1219a444186230c4a2dcc17c85b523450a366e187930f22217434b8953130e0a326e1c3091082224c21a844f088a114c5718af7159a2e141d3816d1c1650024c3c6f70b8e309c78c85db0bae10d458c87c30cf6091c1288acd0c8a370c61d83850a420104085835927d5254e42f86f7034606dc38b81b511262c643dc867b06f22b343228c3b0eb714942908109289d0a363028747142a29544e986f70a7a23d447788e50cae0a344a988cd1226017c03184f30c4e032c53f81e50d12211c57b839f0eb5252e50a8a5513a6201c29e87d512962ccc95f92c30e061c1c384866911060be478e8841010e23bc5b9898712b620c4a4085b51ded3c7650a8a5513a63eac3df824f241a3c7453f494b8dee18144a5839f07462bdc53f94978d12211a4a5c6970faa14f44e98a55142a1d1c4a588931082309c30286f7292e0a34172920722762bdc46093f9271e07dc03b85950b8944ee198913aa92f224c4208c270e8e285452a86f70d2e2c6447a867b290a433c6ee8af7092a2b3474a864514fe141c33887c1291b0a148ba428d942a29544e98657293e1b6c146494b911e06dc7d587bf0f7a093c2eb8c4711ea2544786865719ce145443180b519de525c313462f92b652021aac537100a523431783551295528e0328b9112de2dcc2f890cf0ead252e5a48b411ad621b44a54ee1972201ac7708b72a9430bf4044494b96a62254448884118ce276c50e8a5d105e20b47ec9225166e297450e89db18ce22544488841105e20b47ec8afb290a2c7422bccfd0cae40fc30481b3017618dc1b5808719ce252c1a88456a44b19a43698d931ea247644414fd9837243ba1aac62f169214dc5a0948d1ad620144368354941b0e7c38487070e062834449884111de256ca40912b1de928361cf87090e0e223c2228fab290623bc11382f305f2236c14c8a0d00910d565a98a9f0faa0d526eec2510f8237741bb435599fe20bc37b89db143a29744168355071e0e641d18ad115063f64613949f1e422c727ecc9db143a297421a888f1d521ef458e85d7293d0d564168cff105e276c50e8a5d0a7a1a5c1aa8afb244a309ca4f8b1d290a2cdc3849483010e089412589331fb1527e38b865716e62e44a4ec6dd2731520e3848ef4a7032e8c128834d2701489641789db143a2974447922529061b7432b9399a0b6220a1aac82d19fe20bc4ed8a1d14ba1a5c0dc922500ca2e44613895f16e64e6438b8b1d06aa5206003824b0a321f021aacad1184e06e44ed8a1d14ba234c5c88cbb16e63b248678709036a218c2488b3708023a541aa8a83016a19c4093539984a2477c9c0c7c106ee18d40da9480a44b276c50e8a5d111e1ef4a41900109e21b6c9c0462fa91a14dc3178b3f104621b45a6462fa91a14dc40287d5273218bc912548b90da2a8a912c86d244947ce41a92a91916441c66185d7088a06dc04388ef124a256c12c84d5041e218a317cd6b0a7a18ba76cced909a614642c2893712b118be436910719162f9c41a92a90496094412788910c5e1214a4e81b70bae09441278037010e23bc4a5895b08ae1354a4f88628c5f1a5ca4e81b70bae00dc62388ef12b6135443191f3104a522a26ac5d70c5e135428c549f86a60f6466784d3177552764118a64a3e70f3c8f9548b926e24a4a455399a91a21b429b8a9b100a1f5434b853d2731526e460949983f232329cccb45142a29544e988351ad6224464592a11ac63eac88385d7188e06dc4a88f0d11de218c4ad9399126a339c1e890b711e94e665a28005016a146431690672732525e36d84f2a91b523455c5495882e222aa46d48d156d524e3449491837606340fd548f8c0a19ec3bd548d8a6e35ac3ea8697291a121454589f9136628d441a8c8b2542358c7d588910bae441c0db8c47010e3c344a5886308ae02dc1a9874719ce23d2a46c5370faa337c8838319106a224464585d7006e35ac34b8ab517ce28d45458aab188e358c7d5843d104a24a449b8f0d10c6522e49a80050b0a205ca44c8270625521e1898816a90b2304302867b0e3e3f6c903877aa90722443de8fab1126175c0db94819dea23d2a3fc45907e151f654d8bb9159951ee0708bfea8f3038409554778a420102a3ac8c1074e180c42685fd241e491c25f5473a48e0e1aa38c60300ed51be3368adaa8db1d1c34a4a6d873e0e84536546b95ca20d4573540da81a2aa2a31c38f28c6397aa34d0390d69191e38f867b0c8d)) (q (ReplayFast.packedGroup 6 0x33fc633882f2945431e3c390c7152218144bb8a3113ea26bc448883f10824fe444a871f08ae2a52863ca3113ea26bc448883f108220bc4a5889481bb0494863944f01b927167398e9e8c8325a42f840dda4ea431c3c381250a6e0d5440287d5112220fc4208be727d6225422b9485138a4ac444a843501ba1f54a5c8b210e621cd47bf864125fe47c46eb46418e6a1cc47bf833f086a483ca569393074e519c7548bff097e013c32088490add27161aa92b10faa04948639275290a1e1c5f393eb1122210441f889508ae0d54a5c8b21157a10d490794ad27260e9c83d8ea917fe06f46db89c50d6952e644a84350f0e4fac5f3882d105e489455994ad296f2b84a5ace9f18471b7461154858f0e2f9c9f58aff15ea52064169224a4eb431c092853706aa20143ea9275289f4f3ca14c66914a149d624288c324ea01d42ca860125ab4b5442b831f1039431e3c381250a6e0d54402860512ee431c1c7839f07320e8ca14871f0e4a1c84a279481148150a63028977290a50a2a27d44f290323043028895086a288c37281f720061314344833f132d513e5018af114be195c3048c21061233ec43188950366513aa14c7870faa4faca57860512ee319c44a93f928522bc467e86090366218ca27c8ef0176240c07950c786aa14dc402860512ee04943ea944f0e3e1c9439090c724ea5202a56d20f295a2e12a41c33f08b645fc2615481a95e1e1c9f58be718ce225421a845715e248dc460833f22fe130c9078aaea18f027c0518a49052e195c30490c7112149d62428895290220bc93a544f8a6e0d544028125289e520c3ea94af0f0e4fac5f3860512ee319c44a93f9296a115c57854b5912a10d430289770c5e365ca468aaaa95b0fc40b394a8a89f18144bb944ea90712143028977290620bc93a912aa9071f54302897729031214a57878727d62f9c6338895129649d6a568abc929720b47ec41258a6e0d54402894b024943ce4a982d5083a382c94b927507ed3c8621a8f2127ed252e37b894b0dee21b43f380b715523c8690289528f5b078433b8f1e851b21b451a4125851a1bdc29b8355100a14f43ea812514b228644eb8a9d169a1eb459a93bd259e1c1c3848669110620b441790f327020c3c1cc83a3159e3c84540430f9dde224c187831905254e0611287a50c56188c0c28cd0a1e7286452c88eb21e633223d6c6f71d1a2be41cf87ac9d1b18144bb93f89a87428c3c04977811a529a3d6c74713ae296437b88070a7a1f5434b8485037220bc3d6862d0c5e50cc4498c271d1a020c38c8d4312ed3a36421898d1a8720b45c847ad905e06e44eb8a1914b22c6c38a87170cae18243d68b91293e24444ac832f088a125444981e506360a5c08f811b0c4e3a341c147ad89e21b6c3d64125851a14dc1aa88050a7a1f5409289af13ea28c45518d4315321c1c38486690da620b467f882f16e623aca5993811722410e4b490429a87520430286f701ba529c6a187d519fe20b43a38a3113ea26bc37b8697072a20bc5468f1d0c5e309ca4f8a94a90318143a38a3113ea26bc37b87d50d2e0374a538a0d1a874fe45484a0d99fe20b40dc882f1e3a239c5c88c2712662dcc19981ab092918be33d8c3b0216350a092c125051a1bdc29b8355100a1f5406e862f073e0e641d18a0d25a22b547908a86941b52bc4178efb105a1e1c9f58be70dee14f434b93811e3a2834613949f162d4e0638387090cd21b4c4758f35110643ce4b481811c0f17c43ac4a0d95963c8453e462f8faa52bc3c393eb17ce14f45068e0714ca4b4457f8b3b0c5a1c1c38486690c5e2dcc47588ef00be018c11382f311ae256c3d38299052652042758049048e094478683ad15aa2af406583a70c4a0e243a590f29c0f3bec417882d0faa52bc3c393eb17ce1bdc29e86970c5e2bd478e8c272702527c77b8acb162e068c55994670c8a15ac7035467874e1494290924728cd381e1d38e072492491c50784ae9a87191432485250a4204249d68bb68c5f52bc3c393eb17ce1c0c3838709290618bc4774a0d8faa1e1c9f58be70a7a12144618d4314ca283459d4d439a863bee05280a114a219a477d4d43905e20b43ea94af0f0e4fac5f386f70a7a1a5ca598f1d1a86309c2ac856b293e191458b54b38e0e1c245b98b9129631b646eec4091105350e417882d295e1e1c9f58be70d2e06e45068b911e3a309c5b981ab24861252092c537100a181414686f706aa1f5406e8d43294e521409294af27f22bfca56839f1bb952be12788411ac152b621a937f291b44448e94ddd8f0e4fac5f386f7225652b433d948d1bba2b52a56cb210e2a2c84a4b87170cae41745c9549789e216dc9ba548d984e4fac3a386f70d2e18b433d8e950c8a23d45438507219e19c43e0948d0929049630294a702495216302944f073e0e8c52094971459513ea2793f91481513e05180a1289e1252092c82d0faa33fc417878727d62f9c3a386f70d2e3c74613949f1dee433c9fc8125073e0e641d18af1285350a456141258dee4fe40da81a3105e1f543c393eb17ce1a5c9c08125290a2bc29fcc60511823f6c03b81f727f152ae907845922360fc4a54c2d500ed52160d186f70cf65214561864518761494290810911e74eb44fd4125905e1f543c393eb17ce14f40dc849509222e4465d840112b25204764886311e6) (ReplayFast.packedGroup 6 0x41b6460877512e93bde441882d15661c1c3848aa9080a2adc51a89b313f250c20b5c2ad0dee3bdc0b550318d6a1ac443a8b7a82d73f7c89b80711dc640c435a816b276a4d2a2b3cfdf226e03741a18075100608dc83686b50d6205ac2cd934b0c0e0b3c2b392d2a0db41b477194cca0db08dc65b822d01224dea77bc6f71dee41b489b94e31dc62792836cef70a6e03748368870a063023c818422d845a0b4c183506d8dee41b49f7c237068601c403a83b91182483ca6c94e127de0d849a580daa0db08dc37b91370e8e0d0c3ea869729c63b8c83654e38d6a4f940b593b5002141b613e803b13f626540188963129a00fc8368a0c9def14dc35e8ef710e11dd63ba930ea9c30f040fc84c6a9bb2edc07e86489def1a5c3ea80dd04fa200c15682e50e8e537c11b8343196e537418382cf1c163bdc00a54df93c628945328b4d16222bac3c3866d09de44bc9aa862310c2246410382091ac2223c2ed884107ce06c447a54dd846e1d1c1a1807105ca1bdc34b8cb7060e0b4c167937b27061aec2cd80111def068ca6c8ef729b72b946098af8a9b323040f889749def532c3c393eb19fe2f9c41694d909de3f9c77b8f1d184d532ea658adaa9b351bc33694cb98262bba9c1c16b1c164e0a9bdc97f011e024c01d803f18260ad41dc8a5e855b14dc15680dd156a1bdc95c94c3298a4b0c90594cf05ba0b6c4c7816f0d76304443391b18b2a067403b42ad8dee037440194cb055a3f3c96742ad81ba1bdca6591b1055a4dec90554cd8da627ca9bdc6f725724dec16e82db299a1bd42ca86bb02de2662a66c19d02ce1aec2cd899910cf505c4338010a6f74deca6686f4a6f7059c9bd42ad81ba1bdca6591b125720ab490552b98b3a382c82884a4855b0374a6586f723624ae415682b329a6535e03992b2a9a701dc88894ab833a0d8295cc78701ba200c29b86f7299646c4a6983b9299e0b7416d92b90b2a31bc4ce803b007e4c86990912ea5731af403b948d295605d421a845d1c164ae2a69d4cb1186037440186f72362534ca6ac5c110ad534e03b94d102ce1aeaa68c59b0c0e4b4aa67d2af299b165440f52afa55e01da8d8cfdf298644dc5d491b0a9971bdc29b80dd298a21c2a64d0510025531e1839129044208b4897899ca98b530c99254a78c06529aa61c41906860b5411b8306a983059c35a54bf9f2e52f63a88b910b963a364b5948481bb037474694bb90da2aea746c0dd0a6e2d0c5ab8e8d1ca152e60678126a70f393c96acd2713e12ece5d9881c9d1b3a3429b8870a4a711147ec4ced80ca2e444b78cec9d5b20fc28b87bc99db2dcc2f88cec9d1b03745ab853716862d2c4028ead1d1a494c57492d518ce4e1aa51c3a707094e1e4178b39105a298451089df138a225296ac0dd169614dc5a18aa116ae20147568e8d167220bc9298ae90faa20b45308a2113be1c1c38494af16e639cc5c852538822494ca468b8507e21654a51816d05b6382c00a52539c16116c22e93729d1b18144608e8d0e4a1c849c393729d5b2bf49298ead1d822ba2756cead1a32523403a85950c02230c96a54ad88da11ac9b9548596e617c40ec87549d5b18144bb948d1d5a1c84a1e525396ae023437b94850b2a18042e289770d7a4fcc92986bb27f2528e6a4816f13e1521637b8b57105e0234a428b3927e61b4c383870924a620b49fc948d1c1a298451089df10822dcc5c8817500ee1bd47718ba913e1521637b8ead15d24fe436e86db080210f44038a611442277c6138893108220bc4738b91125a2dcc0d883e322ce0f829fccc1315d13ab688893f9175244dc35889f10b360b7482883f702da3ab29fcd20705aa2e3c89483f713e21ab46a452f985a64be2929c59d2871115e26a836986d2218a1aac82d105e33fca5941258142028c24a40dd86aa14dc402812501ba2cfc22b848990da2ada22bc9d71432296429e8b4d08ae169c2ca8601011a17144bb86bd166a19a46c98891112a3b949294457969a275c50c8a590a7a115c57c8489166a4ef43348d9311222254772882d24a720bc18e94a2891323043028e8d0e4a1c849c38a6288af3b045728895086a474c8888ab681bb049429b8355100a037404692530912115c9fc5347a3da474c7058819252e370c8d793ad0b3a4d1c4c753f9912a10d49fc8bf310da474c05b8ae2a7f310d47ff9388891312244368a8aa5ff004479e448988ae02343ea8488a18f172c3de4489a4a614f4244944f0f0e224442093eb218d12263c3889110822f9c9f5944f0911494e2ca86010dce1712863c895086a319c863866925fe1af44368aab1172494a97fc7530ea2433c47589690b6217c2863caf517e621b48e980b715c1122644a843518ce14f4760844716d6122486392758b2a18042e250c790da2aa47ffd1d3240a3ffa244c66911d6235c1cf86bd17321d4c68982e50912012477a82250531115e37188b70c0a222c4bb8bf310ae206c18f830306910376092853706aa201429e80dd13a6295450a8b4508ae2ccc95f86691b26220c4488c670ea20be442085b12945115e3028977218e2bdc460860512ee285452a89d31122319c44a884114464fe437281f70e3e400c58c86510c12115c3db8636a18f3b045718895086a474c8888ab481bb049429b8355100a14f43ea80dd135e27d45188aa3218e2a643348d93105a))) (q (q (ReplayFast.packedGroup 6 0x22547608435271225dc5998cbf244925de3d488f28b0b0acc0b580dd10061f543c38c670b0a351c5f38cff27d64f3c4bb4c6b905e27124bbc895105a20bc4a59225296d16162c282b302d6037440187d50f5231ac03b817518ce224444a8841086a23cc3c3866d09de44bc012882d1fce4fac4178e9f12ed31ae1728c6711222254420843506aa25dc7608a03148226fc41694b492ef26ec4ff8a3d12962b621aac34306a91616159816b01ba200c56d85850f523b0444a8aef086a23ce1a383b91182483c25f47a98c0625da2c2ca45140e270c5bc8b07182652021aac3b90842230425f42b381ba530c0b58895086a535ca46416b8a6e05ac5a18b571ca205ac55d816b0a6e277c5108a6116962d0c5ab87a915d2161459c86f706aa349c1594585905a20bc2c242b3811a481c159435582d61ea45ab86f701ba200c038835527e63f7c818435581ba1bdc1a18ae906aa44dca718ee313e11ea60b58abb01ba200c0b586f7298a3f3c9f945858e0e1c2473989c519761ea4449422d85aa44a411689f08567529c03b82b318d627c21aac6bd196e304c8368afc855b337c64591070632175c623850b036e23bc4948937124633141068259089a52220b5c16b0a6e35ac06e88030faa1a5c15689d314aa285459f92e716122d045a28cdf1916345c88383190bae142c0db8c4711ea24a449b86d3110620ac41483d30b0a521a156c53702d635ac06e88030faa1a5c79582ad06aa278c5128a65169a2d4c5888aeb19be322c883912f09de209433688272285159e3368aee86ab454441683551a8e23cc9cd87070e1239cc4118c0b14ba287477b8b4886ab208c3a38d6b161a44bc11082f71e390ab60b585371ad60374401827d0faa0ab44f18a2514ca2d345a98b1119be322c883912f09de2094336882724110ab68a8882d079e0ab46a3939b10461b4c6058a5d143a2d24586888306aa13bc2b39314855b1d1c1e78697055a1b74411882d0dee481c5d48a5d13b62c3489782f711c62474114820528322732156c82311062c341fd912f04420ab2795cd6b05ca0d0c795943113c628945328b4d16a62c44575912f0cda13bc4128cdf1916441c8a1c319040e175c80091431ec550c634b915105ca08dc78e86d328613c766b5827d28621b744168823110229744ed8b49161a2b9c65d88e31e3a33fc5e28927123a0ba4114835107bd50c64118cb722822c3498d83b909de338a795c2e51ad61bdc79587471a8e3f7c6ef915113c628945328b4d16a62c4466f8c8b220e20945e284ef24130c641039001188e450e78693c69bbf2ea403a8419046e0c1c16882cd1bbd3cae34b8f2b144a29945a68b5313ba18b466f8c8b220e0c642eb81b711e93cae79588709f2b23644b5804721c13cae1e780750dee09f434b8419046e0c1c16882cd055a1af45d48ddf8d6a1ac40b68ce1141b024c2d042ad9046220c52e8a1d13b62d24586931b105a13bc31580c9030a0d848ec838f1419084e0c686b482d714dc1098ab504260ab40b58d270dee14dc6ef92c31e561ad4358859500ee05840b2904b131d3cae06e853710062d146938ddf257e4d641dc888307f63cac40c859514d61ab403b819d29a2031a795cd27131e08bc1b0819d2565377e04694a7240e01dc1598c6b131d0ace8a1904a842705ac04682ad01ba200c13e87d504262c445a68787225e19b417b84ef15d6299451289e3100e1a5c1598b3b0e0e1c245088e87278e3afa508c8610c1e246410382091ac2223c42083e707be23940bd8f2a85672c445a68787225e0bdc53289e3100e1a5c3a394a729be01dc2db81751d7d084e156816b1a4e1bdc06e880304fa1f5410982b31bbe1af490486d314213bde67f88eb1f29377e44182f91ded0ace693808d0dee529c903807718d61bdc6ef8998842705ac15686f701ba084c159943124131ad43588165241150c63ea880311e6349c37b827d14221c1c38486d30faa09f44018d27142239cc44182f9105a527c9598ddf9bbe412e70593ac9423351c59a8b07139e294450889f30f0e20b42778205178a20bc1148919123e4f1c47348f3a7f623cc44142b381ba200c156816b0426351c69386f70faa1af4159888307f60be441688f31826101482587030e0e1c2440c859514d61ab403b819d018e53449678a49138e282ca1854d181fa464e34a8644a0972cd45838af50f0e13bc1dc904b17890ace15686bd11061f5406e880302d6084c4798405105a0be41fd86f723261c1c384949f045e4acc0398193033a0d8435d83b905665342a4fc9950062258c4a69430a327351c58389cf14a228444f984ef19760814764862291e720b46a38adb15c226ec4ff8a3d15ca13bc1aa862b0acf06148ec4213811a1bdc401827d0faa529c9038077226e159c63586f7240e44dc04694a700ee200c3ea821311e6382c89b808d294e4eb49d5919291e72654018899d12c6253400e84ef0f0e20b467f87150f4e0bdca4f421382ea481c89b8807281e4f9435a915902a206440c692d311e610f4200882f1a6a20b41f183e1062e084c16493ad125a258c4a688e6a5a723044ba456782ea1bdc56d89bb147a2b942778787105a1e9c17b88e7123e08a41028c6b12fd05ae15686f70a6e03740b58b4525a614dc5a2856715694b4e55a834325a644dca718ee3131d4b4e35e8cb726b2) (ReplayFast.packedGroup 6 0x24dc66282ed0625047e0b5848903761f5429b80dd100635ac13e811f045a1a5c41a93eb1b8a0ab4159c66d09a908b60dd87f902d5047e0dd811f0faa03744018b0d106a2b6c66f91071706091c21a940519462b1208fc16b091205ac0dd887b02d61f5429b80dd100606ec08f8d6b100609f43ea8697045a0acc1aa44d589de3f9a159c7d504fa200c1168697116e21b4a6086b5111605b41fd841723da0fac30187810ef607440fd813b0ca219fc1538b65284a20d44e293eb055908b64e18a07161a0acc413822c8567291450388b71116105c8f98aee823f35ac13e86970d7a2e6437182e509aa047c59f92e716824bcca108893182e1ef421a8cf12711047e6a3887f04fa1a5c24493eb05664f3c6e2889518ce2c3459b8ae7023e3d8a159cd4717ce4fac11693eb09de44bc7f3862305664fac5f38b3715ce1c1c3848a1089ab35ac1e784d514aa2cfc9738b0916822ccc4498c170f7a371438383190a16311c49dc929126e0c4c66244d58912135443dcdc50ff321b455c44d597ce4fac11683559a8e4fac2778fe710da2ae4159c835055908b66a38a45161a2c1c8838c8b19be1c0c3838709104a0c6446a88eb1976257c28c84d509d64f1a0ddc16b01ba200c159835516962c3c0dd822d15d21fe41168ae91d8238b444a897715fa2b4c21a88b9068e0ebc43d888b267213143a18ea90852394a116c93b045a165465a9386845b47b48e98e0b287906ee06e880306aa2c3c5a582b302d608b457487f9226e2ba47608e2d112a2bf4569843511720d1c1d78c59098a0e14705881b0d6a27c40dd8e348ff32e645008b1f1d823d6457e422d845a254a1aac2b302d60374401853706aa1fe459f8b09197e2b8c3368ec11c5a22546848af7159a10d458c83af0e621cd48be9400997f24ec958934692772e6435491228ff34d843fc8dc321dd1fe64018dc30faa1fe4958886d100e382c6a3889110824f3c63388950f0e4fac43f8cbf0c0e068c5b988f912762acc8a89405068e34823fccdc326c222dc3d4871f0e421c944458bf3112a4f9c6cb87f9086a099403647f98ff2365456e8ec115e1370e44a84351ffe4814a6b494ba3da222a1aac2b302d6037440185371296370c5718ec115ee22e41a38355111634847ec86b09297200c3ea8f21129643cc877cae51d822be445c83471116348440c8fd98b722fca4a5c7d51006450c790894b226e201c35a86b10b2a166c43693ab197f181c6a38895086a22444208c67279e1e1c9f58be710fe32fc7608e2d1ec623e449d8ab322a23f645774cbf9a8e2b6c8d9912f067a0bdc6908cbe92971e1c4a54f218d7a2e643718d4721de2cd43a888950bd64d4479050ef8f0e2f9c9f5894b0dc6351c9e78b9905ca1af4403887f11222254633884106aa501465f8ec11ec62bd408fc8f91276047a65fd3cf15c22b6465f8f9721dd0ace15994bb02d53f3e21a843d089a2bf47e78ad2a413078406843558dc62e643738354845b0d0c95c841d04590ace29b816b01ba0acc4ee5031875e3164718801e93bb21b455a4355a6a2382c30342b38dee200c3ea82b306aa1f5440182b30dee27748a192ce93bb1bdc8a187d5100640c44ee92bd23d321b455751438dc622dc4f4c7a911161ad40c88f8b00ed0d563288fe926021b8c45b87a919ae1dec0fa81ef0bfa01dc9da936e8567122437b878705664fac5f3862d0d2e0d544ee903111261ef46b081b70632175c8a184ef225e3f9c10382f716e63c344f4503190da27743c393eb17ce201c43f85db10822acc38484ef225e3f9c17b88e511aa2dcc7659030a2a32f9c3c3912f05ee3b2c08f514394a223d2818c8fd1312047e27786230c5620cc30780610bde3c7c2a7811f01a13f665628fcf97e60ebc7f749dd90da2ab24d2c7a70b6a20ca4a5d2b912a610741a182d5298d0d5637188b727ca222c89b86b50a6a064432789a510e90ace3288d470dc64f9489b92c082d714dc15992ed0faa0374401816b056614dc1aa89dd25e64b649148c6723d219842888d9501c23d5c5f389c51916316c44a8f9f176a091c21a8ad107160ea499848d1830614321aac2b302d603744018537285e3f3c1aa92d9112222546338835108210d452e8a1d13b64c6c4688ab9281e20bc4a58afb068e23cc2dc930e86ab3f3c1aa92d89f9f4c2c4484355912222546338835108210d452e8a1d13b64c6c417894b22a2234457d8355240d3d6644a8e2d086a2b4c77183af1c624b524bbc8951d8238b421a8afd12ee2b4a795cf5915512716052809f149214442a647f990062b6c44a8e2d086a50144bb8ac4856705ac29b80dd05662d2c5a187f9157525de1d7834710061ea446084c5097e07dc0f881f900ee288c02883050bfa0ad41328a468ff32d5c3fc8ae918ce20b44178a611442277c44a8ec1086a271457e897716713c767168ad28ff32d5c3ea8803161e1e1c6338bc5105a0bdc5308a2113be224444a8841086a3f649c387f915f90ace29b82b310e13bde2ec85cf1aa51616043818324dd0ace403816b0a6e037440182b30b0a28945328b4d168a2c44575878718ce44bc17b8895086a4dfc7b1897712762cec65f88328b0b0acc0b5853701ba200c77b858514b228644eb8b0b15ca19b44178891112a10d418e93f708a225dc9de8b352162220a77bc80313a6295450a8b0915c6)) (q (ReplayFast.packedGroup 6 0x5d40ce819f06c222941c783ab086a40a48d5907722920814a6d8da716ba4f049ea8cef1ee604949ac878717ce4fac41684eb1eb53dce5618ad91ee62a427adc82f1826238c5478ac1119a02d45d146ad9ffe1ab48368193033a067c7ad8cb526c2382c95c8867131d41b67ef92b28d5b200c7ff8fdf1eb21af406e90511c16206c40c92b305ba1aa42ce86ad02ea06740cf938d1cb241b4433843508e6518c84789e5274a2654018894d12c626145d1882f09e213ac8dc50959d2627f44178bdb1f3941b63998683176e03f46d34fff84fe03727eccab30cee29ba7c5c325043a09ea7adc2dd23353c8675c809d1d521cc439a8a529cdf18f428a8b7706e938fe064922e9bab10d46ea4cf1967619dc54349ef8ce229fa12fc25f24d525ce03289730dbd1ea616e821e8c5f19ec322461b94e629d46098a868a6f1b842ff877a81bb037455f886d0a6e03745a38b4f0f0e2d645ad861b10062c4c3d48b3d0c5e19cc36984ef225e220c315822107f603249518abe8c5f037430d8803162614dc5a38b5b0f5220b431786f713de2c02514c8571eb620724f7cb59167a19cc5ad89e714d21b4c7cb84ef1a2620bc47192e10c5623ec4e1c60f01a11ea606e861b10062c4c31786f716b22d3c38f93ec8c3703745ad862f0a6e20143d4861b1c7e2cf457686d319e2220a30dc0dd0f522bb45ad8537100a14f43178b47169e2d643ea8b010802220c41789c30e3e2c8c5768b4f1452279c5348697254e3c2430d47a981ba2a945ad87a91cde2cf431786f70a6e03745a38b4f16b24a9c36988230ea62d5455f84111bf23c840b78d27209627ba790c4111bf2121437b925507e62b5c21a845b0732094492783770e62069c8e08b229cdf1ea406e8537100a18bc71fc7210e4a18149d0924e8f5314dc402853d01ba2d6c3178b47169e2d643ea8b01105e1ea44e1cb3d0dee1e1c4f38a69254e20b43698f970ea22e444b585f10b9e431a3d4cb5b0e421c949278e3f0f522afc88887a905b60fdc95786af1cdd261e45c888a8c5f037494c80dd130e2bb45ad862f0a6e2d1c5a7878716b2270c59e86690da6220c7c58abe9387037455f80dd0a6e1a5c3178b5b130e2bb44e18f2125be1ea49f7920f00ee07dc9694f2191822d1c5a7878716b228a44f38a690faa20148d2860503f21dec7908a890cf62c8c7848863105a20bc1a8861b270a419c27580cf1f9f335465d461b8f0e218c1a88353105a1b7465d89610c36231441189ac9387037455f86bd01ba261c5768b5b0c5e14dc5a38b4f0f0e2d644e18b3d0cd2220c7c5c3fb19e2200c1dc8f8a99e32cf43ea8b591ce62d1c5a78787105a279c53484031976255c3348a29100a2a9429e938125b613ac66a824b06a23eac62d90450bb2182428c4cd59d92335446249c38c5e1b8490789c30c5e481c1a28537100a18149874c6f8a0e316a4c3c0dd157e18bc20880dd16b614dc4c380dd0c5e10445ad853719e23f7c6374f8b962644348974c6f8c5e14dc06e8b47105e1af44118b55105a121463788829eb308fc10d94ce98df0f3c4f38a6920f24ae40ba8c6f00ed33c65ad8cf11c7d3c863288671273d186e275861b10c60d4c1a888c49ca732ec5c888eb12d60764703462f8c5e037494c4dfd906e1ef42eb94be9b870b4411992108c5f037429b8b471b8618bc6fe8b5b10462d5489b8ba913de42548254dfd96b6208c5aa92b9157e4444637c5bd1a9231bc4f74dc39b8618be29b80dd168e2d6c5808aed105e20b471f84011046304c5a7878716b2279c534869703721b4c65d88e3167a241c48e862f100a2c4c13e912f0452000c1a8820907be0f9421d815a8c5f258458087871452279c3ea869710062a945028ad70c5e2c8c7848657207e2f6c1a983510b122314275851509b1370e29b80dd1b862d6c4c3ce3f175244dc4f782dd130d370e5ad8b010d7a4b7c6098aed19e24ae46fe904b1b8627bc2cd8c6e9c6b0b541fb4dfd82da0fcc1fb81c905ba27bc06386bb033a50526e1d04b249e27bc16d912899e3481c16a92b91dc644a44f74cbf863e215a65ad19b02ce328e19383f2972f02342e24a11882647c49038df693e30cfc8bf49c3868e41b24bbcae917362b4a443c42711150fb64368aaa855f3e2c445422da98201da0ddc015200905ae8f8845b0985047e1dc8237056903760dd811f16a22d2c06e86f71b89037606e880302d606ec08f822d16a22d2c1578ae9106a34d48838b8315fa10d47e78ad300e60ebc35a8875070d0abe06e880302d606ec08f822d16a22d2c1578dc5045a2d445a593f30d6a1ac45359107086a0fb471d88b9082e0d1c9e443eda392464a157c16b1752047c0dd80dd116e1ad444583ed07d6105c20e941913e20abca13422d96a22c3c5a586e717321b8c8838435110e3f3c574822d0d561cc439a8b9726e5221e9628886845b1b9c8f68b9906861b8c21a822d1c7622e49e49402845b472480783f10d2a1ab46fe8644823f06ec0b5822d023d21ee6e28b4086ab21b4998422d845a1222156c60310ad08b637b887a823f06ec06e88030a6e1f5408f822d16822c249738b3f142a29546b5869719be322c979805b1b8a441c9dc82470632141c2eb8435036e4e24322927128da23d2116c7d5079e2d0458492e7167e29546b5869719be322c6e291070632175c2858c471252) (q (ReplayFast.packedGroup 6 0x2b7456d92fb1965303e06e80c5085a21b4a2d8553114928a667085a08427181439191a525ca1a241099020885b0374062842d003a03146b580dd0faa283c5c489e3144a29945a68b4515d62cec5a980891a621884304880310c62f6c83b8aa306a24a84413945b1dea068c80a8f7e941f02245ae40c5803a35ac06e88a71162031437b873316ba2e24698944f13c628945a68b4515fe2bac59d8b530c12525c7cb88630c6e0d441a98515119a27a641388e2818b007406e88a7116235ac3ea8b8913c628945328b4d168a2bfc5758b3b16a619a441280c51a6218244318bdb06a2229421a86210a7a200c551839f2542209c82e8ef517221c140ec896b204d18865a686690c122f6c5a2882514ca28944f18b111fee144402d84ef104e1c143e0831b278e2e4a062c01d01ba229c4588b8916a61f545a28825167619a457f8b4d14ca28944f18a29141e35ac35a86b1114a27a40e280e110ea031498189d902ea303c29e880320ee2a8c081847506fa0e7c9508827150e3dfc1b081e10b8e08840938e530c421e9a607cb450faa20145888a6b178a19141108695077a0d825c4d14116f74afc41191529453007406e88a7116235ac3ea86bd2282278c5128a65169a2d1457f8aeb16762d4c334882514522c849ba860909de13ac4318bdb16220d441a9880319aa232455189692542209ca4287051de928a600e80dd114e1af4458914116a61f545a28825167619a457f8b4d14ca28944f18a0f1ad6229421a8a290a7a200c6d3907715460384081839f22564a845438dfd03c252e47294a29967619a45758b45169a28944f187d5100a431c13e84ef178a209c3158623044203244308919040e0b143e083df0a0e0fec327864506c204f434a4a23a2ea01141994a0f81ba084445249e99b4e2dea17fc1f70f0109067278090803b03741208803003a22cc1a3885725620bfc207c89b0e6e181a17fc8b30859007620782411006037400e8a0f13d2516c44d889d0e72412c511888b10360bfc8d54a2397321b9c1a1860710ad27a606e87230dc627a2507c0dd003a103c1208803141e226c39b87392096349c1588011067a215c5148607059e535a507c0dd003a10b24cccd091699007606e801d110b229c438440f8482200c06e840f173a229c2388473085a412c6a38884885b1c8c44d4241803a037412088b30ad6412c693945b113a119c4cc42af8ea22aca120c01d01ba0904157840f17322e7440d91af209646aa207c01d10e10abe00e82412566059c06e82af0e721cdc40d82db1ea50abe06e88a5181e5162120c0dd0482229c44d88190d520aba120c0dd04fe2d8c7718241085a103ca2d889b113a1ce4974801513f70044158440f81ba09fc7ef8b63085a3b8c1209211059e103c39b87391ea5103e89b88a50562103c9a54999802226624f9c46728b926565888b792995221623980891136516c37b8885002248dc5318d09133915663a9875e81131ccc44d401d9ffe0374044801d116615ac825855910060d1c42b899500e62e243034995815a26522b5c4690e7222822acc0dd1ffe00740468089100a49d490785590ad6013c05680711a4e27ec40d456b80e20eec06c81f31eb5156600e808d0112201493a920f01ba02b44598fff10da288c03b85eb109a17ec2ac856b1dc64de45ae89f3141e22cc90b874f113a226c72f843508ce1bdc9ad8011200a53343a849f38776131c25f81d103da119c7bf8015002253343ac9004803b02247ff80dd10da00744f980731a4e206c7b988031a8e41b4877c2b101ae4f4415886b5018e1bdc39980e119f634c66988b209ee7037440d801d13e6349c0398089011a3ffc7b9906d009e201403889fba35627ea7b9c9f301ba206c00e8d2700e602247ff886d1ee641b6825873927561ad27b9c0d900e20b7c9e880910d6a1bdc39980c716ba038407d907719f634c69e58af118262b725f3c861143527ee06e88a5113a36e4722884917cd27ce00e80891ffe03744f98995a56621b477182370686382c40c93b50b3a26544f294cd26f527ce06e808d0112201493a80771dc600747ff886d1c1620649da859d056226569c180110e721ad2356c97f182627ea158c9e512fe27eca668c12803b02247ff80dd10da1f54158807302ea01c420d8167291a4abc85a8c53086a11cc40c82dd27ae166c2ce89e513e62654018894d12c627ec4c7803d008227dca6686690f0e2f941ca801d274a182427884eb105e2f6c4718cf71a610ac65b192b281133ffc06e886d01123f7c45982b11036206435488a10d5a46aa7adc8b312ea0d84260823f0d5b11a482542b188be22843558b8481133ffc7ef86bd01ba022440282b10d2a1ab4693861b20da06740cf8e0b1036206429a86a926f23d6c1178361071e229421a8f7326aa431c27793591689431ea658b109ee72c5c5908add1eaa2bc27add1ab11491ab67ef906d00e6064c0cf91d3255e42d4629847305ba382c9b08121002a265c5318011211e48dc075936513390ac61de8d2720da06740cf819906c208bc158814f028a1a3c1e5c0fd007902267ff8fdf01ba200c3568f5b20da06740cf8e0b1036206404486a906c20f2c452930923553d6e4018fdf01ba3d6483680730326067ca698c5307952f9e348856e8d5b200c7ff8fdf0d7a03743ea86ad1036206495980890d52) (ReplayFast.packedGroup 6 0x212c345845f20e9212e39190608d17037406288b3045a1c8c6488089003a35ac345884b100622cc3918c9101121f544118b4d15d62c8456a86211545212e39188b31cd61af4a1b86030bfa15ac45086b108ce28a2345cb1d15ce4214568422d81ba0314459822d08be1a2c20b945711151a2e06280dd045a117c3ea88b3141e022400e8d6b0d1647ac42590750dee513c41189e3144a2d3459d8aa30c1233ec41392a117b61d3c56a839901e2286c1a68ef4909747ac22f88b3100639ac9de8b791be23422345c7d5116635ac5a48a5d13b62c745a98b370ad24ffc41686090c4a13bc5ed882f11421bdc3a98fc70ea108b606e80c5003a35ac116886d11660224557874f229e40fa216c8b3113508b606e80c51166283c044801d1ad608b48f5882315d61824431834b0e9e2b52116ca5d143a276c58e8b53166e15a49ff8ae7105a18242758e73208a20bc1a88fce84272c6452a89d311661f545998b61045a2b8c22f82131612200c54d88a10dee10b48788acc885b4a841cc82512041084e52a89d31166345c28888370f8222843a786f704262b32116c7d5045a2c244018a9b085a18861cc82510696285a116ca5513a6345c28888370f8208b4216c74f159908b61a588630c2618545da8b770e0a3652109cd951f3e2ed2062c01d1ad603743ea80c5085a0224771886d0c421c8c72c868b045a274c52a8a15167e2bdc58c8acd168a40fc0dc8f5b1006084c54d920704a20b943e088290a2a46e2116c68b01ba031431087231cb210b4771886d011208b440282130d7a481c172884b1046221632b8b209097208c4f18a2514ca2d3457f8b211546525c56a9375072a13ac4508a1b086a33dc82e88e2845b1a2c06e86210e461d1c062842d1dc621b4044801d0faa1a5c4018e6b0d7a212c32892e5109a180c6ef822c909739ac3a4882313c62c44590949711091d2652c89c514891a2e06e80c50c421c8c72c842d1dc621b4044801d1ad622343ea8b411692297450e89db15f62c745a98ad10c12195c4168bdb0d162c3410986bd105e4ea427581b9237240fa345c6570c12144495e84ef0f820c6c42293c7105e1a2a310c0dd018a10b4771886d011200746b587d5141e1884401874910961bdc9e790f1181e274c50a8b3f15362c64566947d285a4a843048cfb106e3cfc5ea80f119ee23ba607c6f710464f3c8f589e3144a2d3457f8b3b1546525c56a860919f63e5c950882717b603c45c9484b8e921884401853d0faa03742168a0f1dc6031400e8d6b1cb221b442589d314aa285459f8a9b15ee2ccca3e8b4525421b4c41b888303720be47b9484b81ba1f545078089079e208c8f589e3144a29945a68aff16762a8ca4b8609073e4a844138bdb114210d482e8ee08e93188429e87d501ba10b45078ee3011200743a486f710da303a3a4c621100614f43ea80dd085a3b8c04480c5003a3964436884a8c431f5406e842d141e0224062801d1ad618842a986f71cb23d6a310c7d5003a037421680890e923b8c6b5886d0c4140863e0863317aa18ec1a6834f01e2339a771c0dd085a03148108ee2a04f004c00a898ea0431ce439b8d771ea53ffe4138b909dc7031421680dd114a11c4239945b1ea522162778609104e4f1c4b9474996822d2459b8b0d163a512428884ef1aa61d249d4442d818a0f3c00e8d6b01ba1f5445388b1085a1bdc3998b5d289e221429e8803181e3b8c4f18a25169a2d1457f8b3b1642525c5518f970c1233ec1cf92a117b6209c5c894071dc13b8e5ae882313a6285459f8a9b15ee2ccca168b19257e4a8430481b90ea2220c5ed85ad05f2394a607cd6b16822d245a98afb166e2c742b4882d0c12425467748858faa2d746b594490c42154e7718b08885b037445388b1018a00746b587d51cb210b429e8803110a154c5ae884b181e274c52a8a15167e2a6c5a28af716662c6495f947d159a0e7c95082510c12220c51b806903723dce4148e52981f03744588b5d1006396445387d51046278c5128a65169a2bfc59d8b21292e2b545518395254209443e08f6f0a2a40fc871834d19ee339c47187051f2d212e5ae8d6b16822d245a98a5d13b62bec59b8a9f15a22c742b48395105a1824677882f04a242543e0863506ee06e421f90008aa739645d78db91b4e11c478d8525237e005c5d48fdf11c110b606e80c51cb2229c42588b1003a35ac3ea8805085a22146ef8c0f0aa63d6c310ce6b2796208c3108b3a9eb72cfc5848b19159a1444304936506db1f041b688628aa715a42a94c0f975e36e435a86b108e20fbc090858d255d221644280dc8ad3454c5a9442d900a09f406e88a71162031400e8d6b0faa1af46a38fdf085a154c6078e6b13a6295450a8b3f16122d1457b8b33285a2c647718883037213b402d87050e020be42b44e6b90462c442779374981f36e472c8435181e274c52a8a15167e2c245a28af7159a220c0dc839521c60be44148cbb1cd62184764825506e139ae4318623069a4932607c82313c6289457f8b1115aa2f142778827072a188c43090dd1231154e6a38b4116a6297450e89db15f62c34417882d037213bc4418cbb11c64ffc311862b07f63b2447d8baf0c1e08140688e59221623843ae89cd0226299c735442d9f522ad2062c0dd018a10b4607873710da154c44e4ee3967e342458c4dfd95ca))))) (q (q (q (ReplayFast.packedGroup 6 0xe445454245860a0912639c10318e5065e26284bf032e07f2711ce2329414a860708a42855f4a8415792369be337c459952a18482004c98692a0a577444403b81670eb935565238f1b1aaa423a887d10f10894ae680782e0a28b14548a252b1887e339a953c47325414a8e82a92a1200a0906120816f21694a860b693df055d4156238930d08e6005482a42af812a1ce425282ae971f11c42398a5e894b1674252424185b62e3c1204bb38e6e43442cd8bb2a53f20bc471527f8b3a0b74047527981e24f0a938c3b724e22d645748abb27e621bc5ae8b4b168649e44368b56a4f32c7c3048f191672288453089df112a3a1c6355271a4e20edc649c8b328b6324c44e5271876e49c45745275857e0aec190827aa4e32bf459c8abb10da3e245ab526b94fe33e4566524d91ee034291ed0291739460e45e9182a45f2a2467c8ad6933b004400a8013133908e61a082391d8d382634486051c113e760118f9c9a671f74699516591764592914c47524c5489e33c9226a44b1fa469e51f3839a47ca909c60b2425446e20d911aa42b2274627889b0e7a40a450f521186e603c407792ba875b1f6c1d64f519d263d42770c1251dc133b67498cec9f3b3a4c7ce50b19d2642c27b0c6791ec118863ef862090cf05bc43350478146411a7e2c6551f8945964369164895f0e9c257499993762662508c8c114210cd605183349233009448c41718a5e05c2731c45b1cc547ce04a927890f3230443c517f8ed645fa72bc73b1cad471e12891c6a1ef1f5c67f47e18fc243da4f8c76b13e1472e3ed94aea383518c73a51bd8dd253028ddc093262146e63c792a0a35f0eac90a51ad8e6646f234ec8c10d3946963f991ca9e0309c47804f2187563c82514c72f1451047e1a0811ea3134d4c89b49b98cb626e263ac68318e93bfe1388efe9c870f3c72148879172221a7f4c8731fd1421e394929e97a302648c445a98b52421a26ec4dd17a13b1e1e08ec6a33716d427951938142028c24b51538e0a45460ec8752a293136431b87010b11450e41c8257182d44363818dc4a1e735ac43150e58a0e4392877c90702b5336630a8cd8a1bb08841b050c796ce229284ac5070bd615b25dac43706960e4c5d2418f86962b0c7aa8a7081b72ed45a640c38186063c06d506d8b82216a830cf1b00224bf282ac011131d409e95f9358a0434ee45a3501d89de2c4a802c011204d3f3e4348abe9f8f0edc00e4f73843200fa7b5c60915293d6e5fe8a94895f491c2574ef59dea192279ec01902193bd63228a6b1a813b8e9988abe9cd72c3441a8b129ca34b9c5a34dfd969248f45a64df1a7362cea6efc8231665370e301920e9adf4c7c56a4d418d6246ec35d4d0998262bf2649c46708d24dca607cafb072a2b425bcd03f15e12d9e04b93349257123c248830b034a24aa5b0cab50f0e2ada514c8b52159266651e9078930b46cc5318015002648dc008908f131e212e1a590548e470d2c8d646a9837e07240a6456b877208bc1b043c588ce11a47bf42b1868212f2090c595275502265758b21210a2b5200ec0dd003a0484158886b011235bc82883c4856300740908b4b01ba0ac43fd87330e464c0458f86f71a122c3a158c01d10d60484574801d0ffa2a8406e86a928b60ac42078afd192615ac9b946a982422d5c57480dd116222cc4258b38881f4f345a542b18426229423b9372842711d44524121803a0374109886b02421bdc39b87390e661c8c1e287fb20a2532400a9237200a00445318ffb133904863ea80dd003a1ff43fd82131cb20f1488592b91036382c16e8121055e4dbc91b801114c6423c4b18031133a26144a6851104a20e643048383196606d480c87c310be1e4c80e8def0bb623ba157c473282e023a090cbaf0241084e00e886b01ba0224391801d0ff61ccc5b387390e6e1bdc3fe87d5056251345b3840f289237f43a48b61055e1d3c51486a90612084c607899916f1303e19f888307f6130c25f93330776181c03981fc84272d9c58b89c714164f2c5818ac70426220c225927e8d531aa491b4a29886a119c10986a98022298c8478a291e790abe5b382af16f226649e5440fa562103c40d93ad27e23f6c99982de855f0abc7a985eb26650ac606e80890e4600743fd87330dee1ff43ea88b311320ac43548b6190de2d825dad3bd29b52d864ca8d3116ce45744cccd0927791aa65b38b4d16a62a8c5888b210f1e14443e090190c7e091c0368ad485631c8c3998b670e721cdc37b881b10324eb416094610b3a1aa41588011059e26546988dfd25662664877915d24f6453c9ed931c8113037404488a494531e3c3104a0f836a3502109cf93152a0e64563421190de2af2044c0dd003a21bc108401d81ba00740448a0f042635bc50bc4711739084e453889f08e211cc1094a0f803a03740448a0f1ade41449764a0f81ba229406e801d011211c4239937316ae2d0c7058e50845b10646e1408981ba283c5ce801d141e2d0c06e88a7045a2b4c0448b4b0f0e2c7c3048b9b15d1283e5078a172112037250bc01d141e0374234846726e622cca2d4a0f81ba09fc00e8b3915d22d5c425cf8915f908b623b84750427516c9b940c588023daa00ec0dd003a35ac06288b3011208b459f8b19168218241098bd50e463244566834b15c61a2e22f88a0845b0374062822d0e46) (ReplayFast.packedGroup 6 0x27fc51e8ae515d64fec8f585170a2243d48a9875111aa52d496d501f8e463ffe56a8ceda63a304a652d23d04d9285e01c8b351596145c28a872292bb1ccc5ae826d12ba141c91e82410e661bdc8f5495d8e6e1ccc7258d9e8a730e54617426da8ae0edc399853904da47a4698426d84da1ccc29c927116ba1bdc50b895d194932d64378b8892bb47ac06d8cfd289e257459b8afb15ce3e245a9495d8a2a145c60a80390c120c243c788630176257465a86d321ea1d4c44194b519da364c6778d29834e04546654ced8da63e5c8a988eb080e32ea65ac0bb01c20c24575808906a211d4673838701d20eac543495d95ea2b8459d875f06a206e436d895c994b285c29c86ae942f1bdc3998b5d04da14e493888a710da513c55b8aab1f1e145428b86091f7e30545548723202a2a9a29cca170a7231a65a88b57157621bc96b4539942e1ccc29c853f963a2c84557886f23f114e650b85390a7a1ccc1368b5d0dee14fc43784710c120c2460a8f8f19fa3efca278c692652145c6528b3715f62d042b48f97105a20bca5e4ca590462bdc59992bf037243d44419153296a101c9a84c6981c20c245a98aff169a2cec5a28f970a2e1f5c4128c6915aa49b41c3838d15460e3c1d582471ede33b45434c698a2e03c47ff8b728a7f1bdc3998b5d0c1214e429e83091f1e33f47df944f156614fc36990f50ea21d4ca5a85cb0be2069c5c5453f942e2af229cc26d0e661bdc80f853910da1ccc5ae83090dee14fc4e38a0b162e2bc458193cb1642220c3a9840703b242c229fc53910da1ccc1368b5d0dee1824437853e8f57492458585538fc62cfa29fd4491fee208c2a945398a7214fc357cabd261a1b4c559453f84da0074453885306462e7229cc733155e285c37b873304da2d7499184710e661cdc29c86f70c123fdc36990f51106138c69483fb196909b63998b5d0e721cdc37b826d0fd632949d287c9173a141c29f886f27e21eac8f5453f84da21bc39b87330e7209b43f587c9274a2e742838b5d0dee50b48f5426d8e661bdca67886d04da531c65293f10a7e1abc5ae8c68a3d73e3c6984c69a9a23e3c9c8453f88e205bc63483f3063e368c888426da99e21b439986f704da14fa357cb89168914fe9768d31171233f4a5780e1280e0222136c471173a1ccc5ae86f704da2c645998b09168a182436986230a7e3e3a136c73308e22e741368b0d0ad213bc9d4426d88e22e7439991eb0e661cdc2388b9d0e7209b45ae922b264e1abc975522b8e661cdc2388b9d0e7209b45ae808d25da1abe30486f719fa3e3c07085070d5e05bc06380c90c4e13bc91546af81221f4c27083250d5e0fe2a68c5071c95156e2ad88548f570064238816f173a1eac65154cfa99e534423a8b9d268d5346399914f15722ad43c4903f155d533e2388b9d10e123e667c80f101de2dcc47c895101a2189ca5a84f2a70b0cb49c250c58fee4312a65c5fb10a1473e13491cea96f52dc35d54c988e62292a63c7f300394f4e23a93d2a98b0ed40269334a6830cf49a054c1968a317c5a654bf96ca2aea936c47524d920464088a6ea96f178c26f914c9c370f0470d4e219c422b52a5ac5b30b5a1d42a57cb530f122d129c0c04f0ae132d665a9380a93f4a9c9b94c5d96222c8462e8b44824344dc0905497962e3e9459941218d62048435a548585f62152a40c3ab070d4af62838545257951f61a18237057d51b62f58854a61b457455e52498fae1f745844d2980ea387439b8739249211c4651816f07e60fc43578d2905c1492600982d7261a0fc2670c733013214c4863924919c1518e533864ea8c311a450f4d9f903216742998d9f0fa55166452945908ea09a48e685e30f99516685d8478853b0d0425e829d060d515e45990aaa89b450455e544b8e6e1ce450f539fa73e0052993d3270f9150f6049816f0d7617742f187cd04e650c61a188549a9b07b46a6542da1524f341f88e1d2849509e3f187e5152550963038854a843099c94454198a4615b2a0bcd410b4245340398874a82b22940e2914d0d76137c3e4540788ea4e72670d14719c24ee4506540593920e32a00c7370e72005276fcb6708f2294c76f53f58fe24732136c01b002614cc13653f181224fbe29187c8a7db14b43e44e1f869221523d5ce1d1c3e1eaa5cccb991c3d4f9e04a92b8a7b7329400953d785f60b829eacaff08862b529e8ce1f07e54ae695c83f8a79b0c843e552af84664aba98cd31919e54f0e0b6914c9c3b01cc70e53c19676194c59053b98bc633aa9d5c2d107ed4e9652987caa73f14b45be539b802a004c9a5539596322d1c9618f8ea71b178c3e44e6b9cd62c2a9c3c5fd0e4221641a284a7240e1e029c2c2c106554e0e1a482fb06060fc29c0d37d00ed4dee5d482d7059a506404853758c122b1a9b7d0cf09211296252816d282e4f7c04744a5812a025c2525361867e214a0cbc33f08c2065a9adc82326a7276c50e8a5d17254d464e98a1514aa2e4a9a5c041007a193a9a3cb8915794cd619e931584ca0af22acc6d30c3607842ac52d9969a2d143c392d89947328c1fb50b98b3a42e49ca531195ea0a4456552fd82163c6a972c883289615a2970c33d05794b6e4b785f0a5b31f645e252d5a58e2bfa962ca83104629fa960c3731d464fd28a6c6bb229a1ad295ed4790c9d448623591208723)) (q (ReplayFast.packedGroup 6 0x1b4c5ea91431046220c87181b9069a29542038e7a8f8b0e5401a8c151bfa0f3c1208b3b16a62d145bf87d7104a450c452843520ba209c77047239052238c12b843f10721f1229fd1f90426090429f90c7114a11e404487eb282914fe8fc853f048222948fc8b5d0e461d341098241114a11cc3ea91cd086a3a5c6ef8b3715a22d0471287e50fc62a0c54f8b0d009a3fd26efcddf24813fd629385fb0ae2138c87a4ddf8426090445284730faa47349f68ddf159a1f945538a8d1a7e024ca1e88e09bbf084c12088a508e61f548e685c70c1210d41ca8e2514ae30540928ddf0da6208c83f888320ce101c41488d326a223f406880ef069e3fd274bc7d50482229421a8ad5168a019c71287e3150e2c4402685270bf644d42b8472396ba47e412088a5086a1ccc60a872314ba2cdc2b48b5315f62b4460793ff20ce417455c8dd910de2d026ecc6091d0e20bc27588d311c623f467b8373174a03bc0684723982a0f3c3918af515fe2904369888320ce06148a4472384822294391874d90de1f9a391cc15048222942398435079e084c34b8e970e461b4c87a81b91046220c8339153159a415452a840710520e542e3806511a6238c9a8896711fa16a44a3830b10be1e543cb901b1fe90c2e871881701a20c2c3a64947872a47ac188834f24121252391cc150c1210d453294af15aa2d147bf839520fe20942e3905d234a188c3d382f71d96234c5b989470e463764206848e8e47239c48f834d0e4608a28d2c4ef234a2c4298fc8250c121e3c431835106a60e7c413905d00ca25bc38291b91e151c163828ef3140217c2986c2fd05c14b5e59a931f15c11f163e283710a2a33da5bfc51716fd48ae4378ab6a3d7202481f4ef38e0a33f40d387569b3f09a49444ced81fe520201ac039006a437c5054b7f8e023e3a39bc34b1d351cce01c80350706282a391cee100d60cbc24743dd961e13bc5a143c796fe2cca109c3b70426324c1098afd23f22ce45ab86d30482229423893f8857300646cf423b8cd22b82109c241245647e41098e290e4634c48148db8842748ac8fc82410e464c3471482131b7210d41ee8737013247ac06d8fc706460ca4184932304760ae46768ac2857348ac12083dd1f8e1c8c8fc930d1b720c8c714809923d6084c21a830901b64c8c194873704760d2c15c92d715e90ae62008ef284773f1c04a809915aa2bfc83b834b072a0dcc0708be50c921ccc29a855f0d060af415c823b078d4c8e57089bb13fe28f457593fb15ce2b6456081b90f1e0e5487188291056215446988e7197617ac482892d0eb21d440ec81e111d603d441b85d3290e0dda39bc24101321cdc6b580db012a2e2453289e316a62b545a28aff06960e543eb8863205e0dcc0708be50c92141c39985350d061ef4543883701ce475239bcb8915d50f761208723245647e49868db9065210d41098e29013247ac04a8737282e45345f281510a0e14a48d483dd0faa4e921eed307171226545128ad5168a2bfca5784ef06960e541ee912f10c6152c817820705062462986ce291a614bae4378ab88e67006439952db95c22b2c21b8af4a3d719446a393790c921484a0b4e979bbe2cea6cfc521237d1c8e120862d1b3e1c8c88592708e4718b46cf91f916ba090434b922b0e4638a410980db1d2e47ac96bc6d324f321bc8ae526d98262bec51d8ac2a3d718245708acb15ea0d2c21b8bd5018a2cda74bc6090c5a0c2453289e3144a2cec5758ad515fe0d2c1ca8437176a35e41b9907f20ba09540778ce723d61c0447588e51d2e243465d88f99e8e0f72391cd9f048248ac31691f916ba0c2444686971c52084c044880711f2036c3918e6f9cde1f5c5718b33159a2bdc2008395086e41ca737c60924da1b4c9ac8e6f15b22b0c887c34b208939be87a84eb09e213bc3698cef0c123efc3828701182a304c4178a3d1582394c46a88ef072a03344b38a1799ee285c737472394ca278c5128b3b15d62d1456a8aff0e021c143eb910f0e4549b65708b33159648f63c38b9aa457090488544e99abe40fc3808705069e0d345b988c9110606e427484071ca547d6441905b229320a48ec507f8e0a41fa6cfd1f90c5a025404c8241114a442c233847506521cdc8fa8089114a0ca404c8c871b3d02265c494af0111285e38287870c1218d407787c116ee13ac8a44a0f8c123efc60a8b3514a22b845998a170f0e18dc1c18bdb141d1c8e8a28722a3f309045d643dd87fa123c17383dc9d2f239447e86d11a530344312473987fa2e4239bc0190fa61cce26f914684830edc39c87370482004ca00801103761ccc91b86f71d2e34a47bf94cd14c6004c00880410076007432986091402188c4ce84e31d4e15c2694c2411a5142067a98bf125fd3a5e120944a9abf194c3048d130c4a364c87a88831e721d4406885ad080e3a5a694c7390e6e500400980112101329601a8d5e84830edc120495d8da618246c98cef1f1e33f47df87510ea6172c694426d8c12218c3c98f8f24f233f2120d4570e66329413682411a621bdc399826d04822d744ae9271194a23e467e80e127a611d49369023071947a6571901f90de2aa247ccd310612182480f8af51482280c56c8ac315fe2be41a586d3178e47ac8228d930a2e144447c863aa03f0c248f480db23d600e428b8515182a513c80f51e995c2) (ReplayFast.packedGroup 6 0x2a274c2130482024c5d48fdf05c223845cc912881b72d9c6dc40c58012084c120803509d209040048213006a0abc06280db0a7e09041098009006a47e495388a5231207245f2853510de129435b8abc8a7319c43348a7c81b700241208213006a036c157c46920e9063e34a8ef481b747e40048241042600d406288a5038a1ad435d85950dea05d495391890a7e07245f28535094a480c324865101b614f435e8507031e2b8c35787d7055d063e0048241042600d406291f9114a07243248651254e462429f8be50a6a1294901933b038a1ad435e861b0d76165437a8175086a036c2af8fdf1f8e1c141e1871d040a063c60990770a7208bc55e418f94062bfc57b818f0f0e218c417882d19a114e629c81e1048e278424a471da356206a357d33b0c362b844ff8a3d15b22b8c57585590f5a360441785db0636394a29fc0c50482084c004803523f24a9c452853f086a11a40e481bf038a3b3c5f286490d761ad434a85070b2a1af437a8175033a1abc8b89267040a1c8c4378d47132a1f1438e89bb13fe28f45718aeb09de20bc4168f4a8f8b019c3f193588e47098c860471d9a8e014c0a2838f0e462b0c5488af70e3a30ba391cc130a722d14551871d89de3be477847058e462bd2357c70527b2091c86044a582024162157cae318be2b92062c2410012084c01a88a503920714a5b8be4806b00449cd40098012382c00482af048200d493888a5086a2ba4109853f094a2b4c57e834b297603145ab40358012382c01a44a5a8c2229201ac035048202263a688a4806b090401a82c30482084c004803523f20abc4529189261211dc4fd4035a3f20abc00488070426223434b86af006a0224234898481131a5c44682130012201c15791f90d5e022401acb5d1a62036c30484a5006a2b0c57b923d15b100d638e8035072a3ffa01ac609182a3ffc01a8b7f20fe0d2c21b8d79024a41741b9825704aa2dcc077890911f23c2a252cacb16661f5c252471d95c226ec4ff8a3d15d64fec56091b315c6068c9aa84f1105e2dfc38e843f16e62e447378f968d5f47e4157800916ba084c12088a5143e10d423491891a62182435787cb0f8a2bd457f8ac315ee2b64369910e8f8b091c38e85398a723ffa391cb3b15960d2c062471d8c122b844dd89ff147a2bac9fd8ac115c60e543128a1721e91c168a78b65205e2acc1b886d31586304c56046af8fe61fd4299881b0fa616a610e82728a7f229423b8a1e894b2cd45708af525b6283c1a5839504ae0dc2157c0090426090415784a50d5e527a252c53f29924dca157c009042609048fc84a50b520abc357c59b170e1aec7ef8167256512961b1846f21a212946aa45a98012382c2d4847323f2084c0048b5d1efe423c0088015002606eca6684731efe117c5c790f5072a10d482e86090c4a0044009801512c600c44a68f531bb221bc95145a98482229229fc59b2246254a185c17f17210b0e4598c90819b3b1c10c827a8113090483a4009848210b48fc8c69001203348fc8cb50d5d0026120869723f20c2c59080cd15d62bfc04488a5086a171c5a98b4d0f1e182459d8b5d0d5e218c1a983510a7e1b4436a886f0c121e3c431835106a62bfc51289e314ca2d143eb931f00121e9c413923e801313ac161800912de1c1229fca2513c629946799153058621bc5a242c389d60024464896716e616a4161883917750226120821323f202247bf84e988ee2292185c0cd23f234c48fc80cd0112084c120830b09d2229421a8477239a4fb429f86bd0ad21b4c9fd871d15ea2a64200839f10462ccc24791ef065a362c3e4453fa4f22e22274c7eb17110c2e8fc80cd01122d741088aff0616084c12088a508ee3dfc9f6853f0b8e10d45a98aeb167628944f18a650c1252bc5a2903f09d20d4c1a886bd0da21b5438e8aa3104e3b2c65d88e319aa23ec275862701a23db4196832f10aa2dcc2f58ef28e3b229423b9459170d14fe1d0839f150e2af45518c491a7e5192274caff15d62cec51289e314ca182481f83511d0e33cc82e84eb19aa237a185cb5315d628944f18a650c121f543f987eb0fea2654a578b45154644bc431882509de209c1a993c70c4e238c01688fb19b6011406840cd8112090472c4089a3f21a5c29f80cd1a62036c2748609011215a49368ae6811334c45ae808901b613a43c7830b15862b64380c34b16f10c2e380860925ae0c2c369926d13fd13a65758d6f16a5033629f8b5d23f20074109888d0d2e03344e38a4914162c5c9e58b21158e2bc458e8b1b072a1e3c871888303720fec203882911c6019465d8903130213a491b85c70e4623ac38e843f04ae344c07a83768e47076466091050eb113a60b68ba0819b14fc5ae91f9019a13a4380c86f154d13a65ae91f90a7e0f3c2748af515fe2bec3698a41137e47d2274c0cd0d2e00d410884e925d60c2e1ca86d307861824312907f21ea305444181b9080e20a46af88e300ca2e4438088fb12ce2dcc2d4843f128e0c2c3c7922a89d321bc55940cda5aa4a146fe8d6b0d2e0e5460a80350f8a03343ee87d716822ccc52a92bf110613a40dc84070e4503361ca8c150c122f6c6f886d320fe43d43128a8314ba2d04743882f09de3e740668a17a0ba3762066c39521ea13ac369882f0c123a1c52e862520fe10fc7a0935311de24dc0668a169507))) (q (q (ReplayFast.packedGroup 6 0x1d36807907d07e51d0e44185ab02f64762391cd992762224a346c0eb0cbe43a22fac50b0a1e2dd22dfc4cb0a31155e89c8b2f0d7e2cea19dceb907120e1c395872714a50c169c685a0853b072c39f42438a4613dc2b840d3809a0f04506834725363b1c52381ed01a60bf4182829d0d52392c2ab943081a7013411b834707824a6c76382631b4632a450680770486034c7b985230fdd034e1e080d30e4508de3a6833b0fee08dc4c28076846f0cec3fb8236867721b407cc80301f1097e5908b2f0d7e30da07cc3c1009a27841e0825f019203e414d874d1b461eba07cc0f90782373c1b084b31d8d097e2df86830d121a3432880f90782097c283855d0aae21bc1a38ebd048e0cec63188b31aea033219dc33b163e2c6c6c08b1886770cec5ab8b390da633ba19dc609067618949ca87d727790cee312939518b64ef212fc25f01aa1d341e0804d10060d1c15e8ec704321d0a12fc74d0676097c04c80f907821ebc6e78803068e17d40668bff0956216a3a6c0f9078203640f98dce867703e402683c103da051404a8803068e3b1c066835b08c63532066c3c1009a033415e425f8782097c06a80110f5e0cec4018da284bf200c02683c104be1d0e1e0804d28fa01dc1e0804d068e180475e857109ea00fa2dfc0f9078201340a588e11c3603540f6874311f2097c4fd874d0b7e1d3447c80f91c3607b402683c10fee21bc50680151e0516fe40190130ae616fca3e80768e9b200c07c8e1b009a0f040a580d511f207b412f80410a460054600874c93f719342908bb6846f08dc1a08ec691f303e402683c10296035440183c1009a0d1c2fd82bd1d8e15d410c851f007d1d0e0268743100639a23a1c0f91c3607b402683c102960354647873f04be51dc02680f91c3607b4647874284bf08bc12f80128e87192c39fc73f00121d0a470c3c101b207cc70147c5823e01da07cc80301f1158e29d88f90c4914ee3058609162903e607c8563009a14ec04b810110de1f1400d8f4c8f8b158c1e0853b03da380c07c80ff009a1d361af92748a7703e42b183c1009a23843e2853b1e36149428f874d002e03ec13d89e1868e0af229dc5630f8a03e41e0804d06763b1c15e822f04ca14ec07e85210c864d2a470c0f90ac60f0402680d501b204bc4ca80c111c215cc28f85211e36044419d9314932b006c117886f18ee004c3a685251e05238606084f5241e01dc1a088e081f3158c1e0804d0fee283407c8f1b0a4e1f1406a8c55189a044207cc7f7078201348b9856301f207240f6808f1c06148c06c85750ae616fc90782b100ed158e1e0804d132a1fdc8b98563012e280c505920e8ac701341e089950fee283409a86831e36149c2b1920f13c227ec1b049e18fee283478d852710de32a408880190a0617ec2b84563932a1fdc026856313c12836133833b0579282e07c808f0a464a4a501c135132a1fdc1e0804d22e604ec1b088df1e3603e40e4808f097a148c4fdc29b0f9d278629385f50ae1158e1a3856293b31afc38ec6f90e3927364598974932b04ec1e0804d068e200c75e8ec7043223849078803130b18044a3c34710a923e689c86bf165d238646f82bd097a0e0413d48df8132025419d82bd14a612f23e2c3c1009a380c2ba857303e616fc3d7d20f251601da29dc27b0132025429d474d807a044415dc22f04c20aea29dc53b00320442391c0f903da373a21cc32f08723db238ec6571b064a343a884e321c91c1605a818517191ade3058b308d5f03f493387d28abf192408080348a7f184479144e9848e1f321f7cf0920fe2c8a0d4c1a9034e0dca1f5c65715e10e4e80e8b4686fb0e4c54242e39c5e214a155cf1b148e4202154c86f14690a7e36d8b9082ef06940bb8f7c84ff20a441588e28483005400880131399084e54883a314e907fe0f28494831f119c25f400984fe002206dccf72015031610e881a80130edc004400b89be14ca004c009167203145ab86d300162ba46498d08818b0024a5d400b80161e6400491d6801747e4004821300162ecca4f400b801247e497640098012084c12080c523f2002c6dc80db08ca382c1f58fc703fe0a7c5f291ad24ca040c1c0858d0bba165c506818f0552087ca4282e285531ebc1189380853f09046dc84651c160fac7e382130a4a178c29585df0d6235047ef8c9f10aa1ec41a482a905360e220ffc00b048200240628db901b611948fc8e0b07d63f1c04b8213226a07fc5f291ad24ca040c1be858d0bba063c2b8804f053e1ad435e8fdf23861bd40ce885505560d84a26429f809e4c0c4ec885505560d849a341ff9b72119470583eb012e14942f1818f228e1ac435d8d41002e3f7c8e1930302ca21c40ff809d07560d840a2829f1a590fae04b853119c216348d640db84820024062800b113622cc06d400b84823964004800b0e9a36e2086c7eb0f91002e0628bb30012002c22f8db880170024120800b0c8a2f948fc9135018a025c109887116fa13a400b810d027a04d41f5858d0d6217042f443eba2220d8471192ae8017002c6b591f9018a002410982410a0e14942f1852b0bbe36e435886bb08be00747ef83ef09d221541a48871045e087c1238dfd24921f02005c00923f2090489a80c5012e084c7fe853128b64e7c22f8be50c8a13a400b87d3043204343e48871027a04d4116836107d6) (ReplayFast.packedGroup 6 0x438c32388611e1a18341ba851901ea0114912829704460cd2323c3bf076e4dcc00f92ff0fbe0aac9278013002a004487182510f8222444208c670082258c4a680311e36218c67b850b0996134c4ce862302fa5334323897c974b2534018885d10be1e4c3c88b6306ea233405890c90c4a25f435e94cd0e3e482a407c7c30026005400883bf076e4dcc00f92ff0fbe0aac9278963129a00c444781b71f56203c4c7839904a211245dc80290c42217c3c888d506ea23344c080b121921894531c6d30e31263e00a801300223c6c523844a901f0aac927843500260054008848508a627dc8dd8f528f871f0c7a9444b889627da3e1c2ab249e121400980150022258c01887c30556493c00f92ff076e4dcc3ef8015002600444b18031086a46ec847825108a6115431088ee8f87224c44a8c2710821bdc477871700691886633883f0bae1f0a225c45907191126430885d0fbe2ee4447937085570024527860b002a004c008911d131e1e1c0048a4f22623dfc43183bf0d92188c2758009149e0efc00a8013002244744c7882d219220bc4b1894d0062208c1208819103615e42cf921300ea05e416f88e319ee35520bbc39904a230bc224844b06962f4ca2f8620805309441cc87df0f7e217c1ba837103661e443e18fab1a6603ac0778ce7118a3ef47cc401f8052493c009801500220024527801f0d92279200fc27d002a004c00882ab002a0044009801f12fe0d2c407401f803e297c1db9373072a05dc014924f0012293c305827d077e00540098011129a00c41e7880f069e0d343128623223a1a8434f898f02f213342778cf7119e231448588fd11ae0564068804b03aa06b4095480f802a00a49278009149e0efc0098011223a263c356c60b20890aae15589f682ef004c00a801113ca00a49278009149e182c00f8a5f077e0054009801112c6253401890c90c4606e43568c131106355417c85b51976238c4838961212e13342e98cf70b0e203c4314029803e297c00a801300223c6c523802902ed0d6e308870d02fa18dc269858682ef007c446827d02ee0aac2404177876e4dcc00f8a5f22623dfc4498da314c62104613889506b60efc00a80130022258c4a680311b42423c1ca8c3512fe0d2c20091fb213612441f088f5174a05da61ac015002600447a988950dee30d4120835b0376530c6c68c1d264a25f25d2cba501d621841a7834d19ce18f26d0cf1b148e0e2c1d48f52986b30d48838da314c530d600f8a5f002a004c0088f1b148e00a21adc01f1b42297c00a801300223c6c5238291112a2f744fb4029886a110c98b401f86b606ec014924f1b42005400980111ea621bc4c7835b03760edc9b98029249e21b47bf801f186a423a6dcca1f14c5368637b8703006b00d491b4d8da46e35e644a8d098dee00d200fc35b037600a492780150026004400f843519b534167728ccb0ea514fe3fa8852805300a40048a4f1ea621b47bf828707f62732014cd05133a3c6c523802906b6074429f8997046e3d4a29fd08f0012293c0dd83b726e60efc00980150022010429f9237237e1bdc35f87529a0b0024527835b03760efc35f860b0c4613bc80283471a091d960eb90b086b70054009801106b648dc6c680150eca0d6c6d092369a0b1ff46bc4765911a230413e8d090eca3d4c15592d31a0a2fe2684c35b1a1248da6d0c01300224d2a6c6d087269535d630288030ae91f46376888a86b735d49278009149e184478d8a470052423c45a80150026004401d83470fa2200c3fa899d14c614447a983b9056a0d6c6c6899686b70ee40fc94e106b605123e8c3471aea493c0048a4f0c223c6c5238029211e22d41db937300260054008804100760af41e0899701d636844ce8d2f0fa2298a6bac0150026004401d8a47068e35d46c5899d076e368c53183bf003a38445274da3802600540088041148e1f3e3fa87ce9b3322ec4454d8b868e230461c4d79802a004c008803b148e35d615e83b91ea535be1ba8377069e0d349584d5f8dee38b2698c60b0cb31b2467a43bf99c219440098015002200ec69892370cb2265c1df886920c10efe6708d31246e19644cb83bf1ea534c63288d09802a004c9964ce18026004400a86511c8e4cfc9b944af895e27da3cac6130f2a218a66dc0150026004444a8c510dee4d2c91b4cd18dae364c4658f351ec223aa61ac7470022004c00a8963129a00c4a668669112a37b42298d9311063b9495b49e5a26227924cac67b186903f6341804d077a040407e8995008133063698b5a9767214c5d988509927040407e93db0079323e32187c898d3033c3124c3781921892614c00915921d3c5794a4d949a0024534471b8c160a1c31182f9030a16d4469806511fa25544c48c2901a2001405a871a9853182c31185b509de20c406880b50166218c4079212982b001405992131fba2f962e98586976f1c0c37c8ad700122b225d9c60700ea0d225d0d2df0012282a39cc3ff0e712e665ad86fd165d2e3e3e4919910312e368e88f1a96fb2bfc5be8ad4970f4c7456a4b7d96b64b441484b798c122c5a5b2cf09161b002429d4a83a79a214a512cac322322b5250bcf071c864ec2507cc2f26ce0dda505cb27165e208c5954a039c662c524fdd0c90c4e278658884ef16892616301885091f34f3442c48e18e5630a23f7c7290ef5)) (q (ReplayFast.packedGroup 6 0x43a225ac855096a2142708ca9f10462a6a213c6ed084e45aa706c33f25391cb66488a290e5937f60fc8df38d121e123c9c79310c6083c3e04df182a60f82396c72d002137a65578e810e06378e0048abe9bbf073439f4dd9840e08aa06bc0d7011d1cbe396872f0021374e2f381cb00211436475892f0a1936e63c3878d04b500d604b80349b47226c44e8d771b4307340084d8d875e315a6bcc46b217d35d60c08cca9adb025c04c847e9aab409491f87a69a6710d46ce4d1d87ee0fc40e284809a173c9c7474d0988e611c40084cdb8e7a0042647caad14022aba5d4d1371752023a3a6cdd30e9919be305866f2192188c08b80cf0196435a61ac82d110643dc41791f692a70b741fb48679c1641445b1881910360044959927f1752254c0ce886698372b2c7168ae085ff230417f47918f223ad2111c46908ce088a5eecb5727f22bf25d2c52f0cd7192c64786448cc73fa458f8a850cc62c3a29cc5390cd52e3e5238e4b26c614a4523d261150a19bc5874a2ba4ce14c4008841108ba05a41f9484f968e2ccc37e8b268ef311741f8453f88ba004220dca8907362b5a083c64f0c9214a434a4093839a35b2048c7f5068e0ada047c08f01260244008403f8a7e26f456b87f516b236bc428885316020cb41ca877916b6106c083803e88372c0456b8e6715d900fe3fa853f10a60d0c03b89bd15ae2d646d78b01072a0cf41968851007e2cf440c85dd231a00440af884f07e6106c55f484f886a07240df849503c22afc54483bd01b2373a3bcc7f50a7e214c19e834310a2206c40c85b90bba01dc00887cb0f922ef48cc91ed1bf246f229fd299007e14fc461476b87264b2229fc7f5068e07ac01f89bd15ae2d6442a90c1048e1f2428385df0c0e034c7678a8914562c8c1cd80eb1bd218f20f5c855020f16e440c403f8fea2d6429f803f020e180c42a410796b214fc01f87f521aa21543b987670bfa00440908b8e807f26f456b88c1116e1fd44278343067a00fc3b58779020e01dc0f581f500222a246508e0b16462cc4308866501d6378a299c34d2049041e19e87f50f961f2415288190b76164c9c68577002214cc0de8648807f0cf41a18a4700ee00fc6f98010807f1fd43e580970686291c9598b3100ee0cf419689bd15ae2c041ca8b5b0fea098c1528e6710322bb42de85bb0b2600fc0b487c9020e19443be85771e5e14ca083c03f012e2e9408380c7019243225d2c507164614cc30885770d12404431e4a4786861fd40398ba5148e20625d2c33d0022382c03987f5171d14fe3fa853f067a2e945dcd03700212e9629f83430fea206442885b9148f291c3e44b678fea36ba531d1f108ba130a52fc45d1761291e8ac919893ef2ef43e549e58f021dfc3028692933b3cbc3274997876238341c3498f84a236024bfc8b31c9a226a4bec5271c95258e3fa8272929b1cec39e8529218a0042407c6651a391f0e56e834b158d1a161d58ea88c6338b43188ea28c8f1a1475146218d1201346ba442b8856222a2b8c7f310a103f629080fc895f2c040048af28897232478684cb0c4d112623a8477239e00421dfc04d1d72040c68581c1223d0aae448831d11290a7e1e08c1a848319743a941bb80221cb444d40dd8c161c348ad404188ee004201dcb67113900d604c8480803f078433a875880271bf476040119b72005400980111e36291c12089f717ba007a018d4b50c45007e155924f112a224c01a8d09246e007c3db903e803f1ecc15583b70022004c00a9373249e22544498c2719b600d46849237183a25f406e884112c600c438b8b73037600ec4a6801f133a18148098689207e0e0c4cb87930f220394464401f8556493c1db9373003e4bfc1118a5f0fbe0efc4498841184e005400980110062258c44a8cdb1a1248dc38b88e5122623ac4a68449073e41747e281e519760cc424a40358556493c44a86f7006a004c00a8011076e4dcc00f92ff0fbe0efc155924f11260a7c3dd886110be090466d81bb1082309c44a91070f6601044b1803b129a00c460e8717070625f45b988e50176037449b8905199e03cc224899d0c0a15c442884e3116e4d5426c8f7f0db61622224c04512f50a7e1db937310be007c97f87df0446297c1cf83bf0556493c3e080150022004c66d81bb1126210461388950f6601044b1803b129a00c4224923720ba3074288871712fa26745b980dd0c0a3d4c2b8886d09c63dfc9aa913b053d11261558d79249d09061db9373003e4bfc1118a5f073e1f7c1df82ab249e004c00a80110082258c4a680311e36094422191df06ee413442f8861069e0a4431088930f821bdc31a81b5108248dc5b988e50c9a2324482850b099603d44ce867b0376188c7b683311d95088e00a801300222794155924f003e4bfc1db9373002a004c008822312fe3d4c9d784ae84471f0c009801500220efc1db9373003e4bfc3ef82ab249e258c4a680310446224c44a8c271082263c1cc825126e20ddc224885f069e0d3467b836d036a132c67388d50c4626043648a628447004c00a80111e36291c22582ab249e0edc9b983bf101e22444208013002a00444b1894d044633f41b5826c84470edc9b982ab249e0efc00f92ff0fbe203c633889110820054009801112c600c422a8b7304a20e646e28241079e1f0c4ad8903090a253491b8ba50f82) (q (ReplayFast.packedGroup 6 0xdee5608559248e1f2c1c0872106f504862ac868914e6194481e87630ede401480f83b715d22b643d989bb147a27fc57188b115da347c83e8f3f105e41649298ae723c230741848adf0242296a863c5e51bbd43060e4810ea17f20bc38188cb1b1e23aa0d2c1a515d509b632b89bb147a2b048a7826ca13b1fec42850878b6e3a12797c5db062223aa60ac09d1f62099479741a59376182c35f86251106061431185b5147a0be465d89070d4202cc0ac81a50ea5108e30586a10d3e30540ac80850b0d06f61a388b308ca318c6a08bf9037a108a6a0c465075e12fa385c60b1d35036e56f86c90736195c30489bb147a27fc67e863d09464d5438584cb050e0be42da8cbb11c6036c4cc4a0f95d62ba4539839b0c5a4d9c51e89ff19fa1c5c38a8d4116e6114c507831b112535065748a73137628f46a091e89ebf110c8954d418c12195c251907d1ebd128e36e8c6886f72b041bd8bff15510dee1db862d0ab22b0423084632366350484383b106f61f4c29385df0d26128a6a0c381213a3502843cac108c2118c8d983b70c5a15641c4908711824b8c3e39386a10f46cc2cd85dd0bc6043472594370dc64c1a840c3b715d23cfc843903d090a28f44ff908100b9421e1db8ae903661c5c67e5081886a0edc57482ab0e1a2b7c37b830915d640f4560901f15c621c487b882317fe0e9c5728ae71a820e142cd859d04de00f48d9507d8db616d49aa503da03e40f45728ac1076e2ba456c901b15da415431685590e8e26ec51e89ff15c62aa44368aeb25f6195c79f882f0372363c82c8ae7137a2a3c830885f208a1af436486db15be32ec92993e511d6225418486f7024246ca830c7e51b1e06e44178f3f0cae40fc4168cbb1722238c929895711d62444449831106363bbc24a8297044a079402288f1023600147eb5059837220a465d9253213e224a81ec3b715d22b6480d903d155116162c28b92a07b2bb44dd8a3d13fe21b44378aeb207a2b8a82acaed137628f44ff839f15522a3c436886f15d62b8c4de8ae5207b3c64817c82f0372363c5c9c82d21ee2e4a6c7c4471b1d40762228892a03715640dd8ac0a0231cbc44d45598ab23c861db8ae897171c248678752932f1c248964559a00a2b845608a3d13fe1b4c33489971e4226f45728aa910de2b8c416882f0ab20e8444189991b26033c0c08c0d21921d6461485cd15da17c487b8709171515668028ae11582265c7908aa910de2b8c3698669105e20b44dd8a3d2022189431180cf09de1562790caa910de2b8c53986690da626ec51e89ff105a20bc4de901915ca2b7c0048aed1dca43dc7908ad924a652cc44a4f21955221bc57186690da6121411b8adb110613bc41682f9133206143154997a00a2b845608a8f1e420e8c1cf8a73132e2b62790cae1200a2b04554901b14e6265c5398ae10cd21b4c4dd8a3d20323c8456f50198e364322790c86f15c620b457086d310fe2b64417882315ce19a443989bb147a27fc0048e0b15da230c7728d1524a62b7444a809d0d0a040c79086f70652462432786830a6a1f1c5d94997955221bc57186690da626ec51e848520322bb4441882d23b2364c82d86fd15ba265c56f501ba00a2b843698669155221bc5718ac1137628f480886251d0e188c06784ef105e15665c8896b0ab2121483c88828ab3044c57086d310fe2b642ac81e121b14046089887f15c21b4c3348aa910de2b8c4118ae7137628f44ff860b110620b456f882f1c1600245768ee520222b642ac81e124a652cc5f48892a02312149238bff20f203840679010932f002457683b11c56040c4cb83891e02444c062946aa0330ec4004846515be3aa41c38e1b15b90efe1da8683077d40460c08126837706ec80a900b8e5e227a802caeb1fff21b4554403b975a1fd444e803b1df13ff645a8dfc8cd719ec3354fb78cae09b2382c0230e0936ce3368fb696ff194c5bf417382d24f9a0b1c7251b65023e0b1808e82d305a404741098212023a06ac0d5011d05be0b7808e815f02bc0474019803205ca00bc01702e5043e00b810e8223005c0884ff58a4a1a0c326423184620ad415b87ff00a13fa60e8877c9fc71afc8a84fb78c163eda2d6c60b0d8e16b43114fc581e233f27decb2f16761be45904f9da7aa2d6a7cccef3154d3df63058af29ee70b6c1954f4d96762bfc0f08a868377405423b81ba9e97330459e4e319c623164047416582ca023a7a0c6490c9e19ec29a4f3f8c12195c6104f2789ee5062638c67b18e13c8e4308ee18cd21892185c48f09220c2c82345cb8cba3e3c6c182410ea23cfc0f185cb121e255c28d495d8cba0aac4ae4029873200a48e3901901e2217442f9455146e37bc47740fb81fe03ec7704f1b830206241204f0f8d861be4308865d1b26220c83f8eaf0482100c744433b82060cea784c0e120913c1e22f84c09df307349d24ef5966a3c3c59e4ef39556110c55f4bb795962edc5634ee1a73e023a769c473002109e619482789d8f1bf46e24eb5864e3de400588209d2f40f40208b9c8dd71bac5f94e81867e34826bfcd7f002139ee3058b269cdf40f45ce90150081394e579843d15bd031e063808e9c8f3b4c55a410588d2130a01ec1050079390e7f18b269c6707e446084c69c4b02740818e2b1e01065e04a81968e5b40543964e23867e119c2624e1b81c2) (ReplayFast.packedGroup 6 0x1d3c7ff42819ffe0a041e28b5a8503355c7ff838f076e014c1408b99164238ac97694af18ba507c5ff83850022038413794650a5a406c6ae8b3aa0372c4497686611ffe0e3c62b858b25c641245054c5d96222c843308067168a10d49238c5d0bfa4c3c24d936d13c2406c5e2501f9a1a0d8280dc38f04423f241b04c5d98a22cea5cccb530d0a3f0c71284651676282c2ab8b9925be182c89242819aae3ffc5a98b4d05021a1421a8465220e4b7a140c3b725da019c5518b4d1622317414092d89fff406c5518fff15fd406e708901b15ee0e7c8eb501b9c22208c57d8fff873e35526abcfff258a355c7084fff95462a1c6abc3a31aab0edc9764c579182483c26084bf03ee307e1a28076878b22cc44e80ad15d62d145a988b30012282c23283c5250a0d2c60f4c35916621442f0842c983f3a6c3088c4f1641283e3f994ca93ff1bf471649eda2360e9c22c8c57170a070e4f681c3002d27b69fe81c3003126c68d49140933314c4322410583e2041238dc8470d5b4ccc397462f8ea21d4c2d889ec8b0b319c41f90bc8a0343dc2c2430b9fda30d2021cfff00862aa206dc67f1aad010e5758559076e2ba406d8adb0cda26ec51e89ff10de2b8c3f184ef105a18bc35e93fb0da61b2456f800915da010c313885d0c1a4bec307882f10461e9ca07871f005a0194573923f0b3a1ad44b7820527fa43f432781238a0e354a021caeb0c5e1b2456f800915da1b4c9fd83b715d2036c56d866d10de2b8c3f1882d09de15644dd8a3d13fe18744408823105e2b9c69388e3197601945c8850111b623ec48e896f294e43f48708d530086048c56c920f0616032c76b902d0f4e218c1058228861723040648a7301a20eec0fc80af098205140e4904a82470c2c1cf8123008d0c2e1859253088a311c60f462f876e2ba406d8adb0cda21bc57187e315d620b42778559137628f44ff86230c56220c430860b0c1a183c41780c90c3e0fec4cc8adf11c608840168009119a0d845478aed040e0e3c1d4904d158115661db8ae901b62b6c3368aa910de21b45718aeb09de1b748af4533907e2f821bdc7cb05c62ef2136c7f5068e36bc42a88c12319036e06d826d0fe62b92136c3b701b61ecc00e8adf15d226ec51e89ff155221bc4368ae315d61b24143882d05f209b41bd8ac10e362bb42998ad91332061483390c915ba19c48d78a728a673fb492981b9112a1c4c5c9437b876e036c3d9801d15be2aa44368aeb10de2b8c364826d10062a3c4118ae7105a0a1c3058ae9137628f41288d810a0e20642bc869f24261bdc0bd862f0a664762136c6c9076e2ba44dd8a3d15c2156411d86ad2031048638984471129036e1bd8add02422b941db8ae9137628f44ff80db15da2aa4437886d15c62bac78c902f04da181481e8ad881b70dec13680db15511c6e458901a81b7002456f8add076e2ba44dd8a3d10da2bac3648657203222c4089901b26ce036a136c37b15ba0484572853d076e2ba4570865d04da2bb40048adf0df23ffc0d2426d876e2ba4570855906c61c0c2a482ab20aa2b8c4d8886d04d90dee0908ae50a7a1c6c576837b203e2b8c7ff89b1876e2ba45708559137628f44ff8aeb105a43dc6f6808b16e623544b785f113622e4436c8883030208ec3ac49b1905e2baa1bdc12115ca1c6c57683b715d226ec51e89ff0cf6283c1b1837b13622b6450b901f15c61e1c3eb8d970dee1914324850701c23604960825104aa453c1a7886d15d620bc52b882d1aa90a7e0fc88c1053d283e56089b1141d40f646088509aaf0ec419d4a0f8c0a0484572871b15da2b6450786f718ce22541558447203e2b8c1db89bb147a27fc6ab886d15d606e4417913c9aaf46744384a0f8cf60484572871b15da0edc5748ff10c8a192428385210216042450787d723d1283e64593ad15cd1c6e38d88f98e52355a38dc00915be3ffc38d437b876e2ba41ca837b15b11c6e1db8ae904762b842ac86ad0c162bac36189bb147a1c6c31246ad8d7e182c4dd8a3d13fe18940678aa910de21b43118ae315d63a1c27586ad19ee4a7a090cc4d024119ae294866a86f70d8c1db8ae90736424c554823714e5048656e83b715d2195c830903d15da048447c8add06f61a74575860511820edc4dd8a3d141e044ca4c8dfd0e4a1af480c8adea0c340f45768add076e2ba4570865d0e0653447c750558e060edc574886b12ba2baa81ec12111f222cca2b921714b523e68f492fb11f240127afc507251923e61db8ae915ba2b641ca8363137628f44ff887f037214cc0048aed142e283c68a8f5f1b221c8c6cb907d0226234c65d89131e5e07fa299c3b715d22b7432b81b9137628f44ff8adf0d9243248229295105e406406585328243401456e8559024240f447c88b115d923e656c8ac1076e2ba4446905520fa3cfc83088f9137a2a3a830c9bb147a27fc929882f23d123e65608559076e2ba40dc907d0c121d1c3d989bb147a27fc89d8aa919761f2c3e4886f04de148c57180af205a4182090cac10ab221fc56e81210ec62bb430288c106f642040f888950dee1e0a3b7c1b311291d8e45a81ba86f7181446088f914b504862ac8add0d124bec090901f15ba3ffc57583b715d229cc24289bb147a21c41bd9067019e220c83e91d886f72b0456e83b715d21af43648adf06f62ffc07089c928d1))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x395a340c7f516d9150631c867302524b1c43f8e1101f6075c3278f790dee2efc6c982ab0dae225450584470d863b9424d41d781c2040c2a092c4825333ac31c887f0d020384085810302124b1464e89bd0fa63de43ea87f11c2203ec123837f0702004497680450b8e19e414b812902560cb40e8817f098a12f446088b307f6462c96f888303ae16dc3a587618556126a340c87f0c9e192c340918b206e10d44a484650e621a1e96f8c0314151a0639587270ec24e840084639a6ae25f49ab87f327de4d5c31c8e4a8cbf123c197849a8c734d5c32f8639075635a231cc5070d021a2430286390fe60e1c1c4894904de294c77c81ef08da1df40a486bd01aa4572340c68124fa355c8c5887f0d0d197e28393570d0249f443f865f2316355c343d2ed251a282c00492df078a3f4232fd2c510fe197c343918325d91a1e37b86050a0e18e4340927d10fe1fcc332885111624b7c44a8637086a18441c68a0b04e21c94008465f8c0a407c02792c50a0e1a0493e887f01f61fcc32f92ed10a2215446088b1065a4b1c96f86650c1218f47e884a301d21c5483e849b088a125424781151102189232fc6050d0e22f432f46398d0249f443f87f31c96141c293852319ba4b144e48dc925da460c31c465fa6ee405a31cc0e124fa21fc8c5829d0cbe453450586f90c2218e26e4c0e10cca437a66ec0ff27b65192340c7f30a5233a466e887f1b9214a478292c50c9e192c37b867b0d02462c97686d31a264b1c81bcbff1ad137263f9852919d2024c3e682710702294c6e49235133a283c2fd873b118640be2548854a03f406c1d48d68a03709a48e887f31b3a301c0e4801106464cd42ad90c49fff208c4168a1d14ba276c6358ae68aa749242a94f7f868e2154987880323164d5c36186fd0ce6364c1558753219e126a747c8b310ad2efe39a8731002122b63f888ad202a2efc44e885108ee17849fa4dd98e5a4a12465c7d52106477232dcb41105629544e986c30cb643a43088241034e232c44186a1120e23fc7968e8f01e61004787491d90fe39ec6ab92ed0c0623046d78853065a0d1403b8b4114aa274c0ba827f123a18149ab80530c0607c44608dd9258a35a4794c3bb241e036481d84c09bb338443f4887f01f62d0441580451962376414b4e7b918240dc6494e25a5da355e4348d6899bb32740844bf997f235a2649d36100213196297853102164f6c0844b97968220ac52a89d3142a21fc5058e7b0d9219bc5bdc34d1a55024611780908a870ed42a1458b8b82181a2a2c52f0a62324a2a1c103180d127e33083c5231622541558ee50dae3ca46c9849a84bb19841e2918b279e364c36b8b7b1dca198444882ab112a21fc24d9069219e363c22a81b30eae4a1431f8d950a8a150c24f8b4113a62bdc59f8ae3105609fc5c8802b124624c412e8e10893f208c41789db2599126e1e98b41105e4d4a1e9c82b10464d42140c8c10bfa4bdc3908fdb0b1a0a021e2c62d0e064e8a183c8c1294a3f6c140c077240e0bfa07dc38f1aae3ffc1408e11078a0edc9768399250a0c1c71583d30d0a2ffca0f838524fa0384008826f28ca14b43e4897d26ae198424d88b325be4124505808d01f5126e1408e11076e4bb41cc92851aae0f141e9868524fa3ffc1838e2b071e507c0088bff070a09bca32897d26ae14b43e480e11efe0fec90785f70b16126c3a792de8937198444190490d7a2e5c50543d3860e355c1408e11076e4bb41cc92851ffe0f1421a8465248e4b7c1e98a0f00a64d5c24d866d1c4a3f0c50591390c16188c60183c689373ffc1e283071aae0a0470883b725da0e64942924707a6126c507846525be10d41c7927d183a22546288a0b0dee127c0fc93a28937483c24d9446893f337424f83450bfa481c70943d39ffe0a0470883b725da0e64942846525be0f141839247086a355c1c788c1095612a41e9849f0fe636a224fd27d0c122d74029868f029e032462883c70c4d0f4e1408d57078a0e3c70883b725da0e649428fff09560c1c9238e2b013a040c712924504de282c305864b18ca48d43288053028a032406a862709c63922183c3c5050238441db92ed07324a147ff8d57071e0f4c342809d112e34b410c821d2036127c2548361060e036463a8077100a17dc42a501b813a1a146968219112e040c80d834509360d8406c8c7500ee20142fb8850a037214c99c8ff510090f4e1408e11076e4bb41cc92851ffe1d3c1e94f7f898212fc0978345203d0f4e140927d20360edc97691dd1ad63ffc2428d5725be31e439986091e7e04647bf888120b64d545cc85b51682295459f8e5123b20f4c8834f7f8e6649f463c888325ca1af436e81f91efd406e1db865725d93dfe5cc92f318bb1a248014b99904620bc52e8b931691046638b8118878b35a4140cabd15460a04942839910d24bb2140cfff1aae0e3c14088b311824b7c59d83c5086a3144601889316422cbc712930a878b2cec34292a1070d0a061c78d571ffe0f1496f8281112e2524a3980ff1efe507c706930b03f231724a4c46108c6004244bd2470d090a061e28281076e4bb4033894905020f146ab83b725da019c081889692934b7c1c78b53141e2d344a48cde912f2c842fd92df071e0edc507885117324c2c00e824714160e143868435112d3176968889097332d4c50792ca878b) (ReplayFast.packedGroup 6 0x224c41e83d310461bdc046828123164b0c36c85311106193c0c280e11e460dca140c5fd0502178c18344778faa1fd4708887f01f61fcc04080ed015a4b7c22e8011086a2254210889302464a143d98a5d06b20972210c87f02464a146c887131bda49f4505918b0a620a021accb4126ae414c126830f0622218414b82210f4a35a40228411258a0eec1b0931b1f9103b621a87f51c2221fc07d808102464a143d9930506960d6450e8a5d01da30bc126842123c24b7a210cb41105e10d443b887f001211a450580110b8e4d4c2028df081db2d0441789db260a10d443f928510ee068c241800914160554042834b07c20f9c61783731102101410680ed036a1a8c35084d71e910d6643f9285260a0d2c21a887706b24b7c0048469141600442e3842102aa0dcc1f083e7036a220440986a28843208c52a89d3142a20ac1a58eb7185e093412483d302ae10141f04359869610d4446848303463f4c6139053080a0f4a040c87f0fea03ec09192850f6621dc1848081086a116c23392df184e4c141a5909b093601542028fd304b904a6613889510ee1c2424d80551ce64bbc12e408186121fcc9ab887f0fea38443ea848510e6048c43b842125be04a493e84770dee124c505835923161c24040849b1ce635a40218411170a0fc49dd82d70a5e05ba1acc09501324e84301835902e2505c2d086490eda1ac2249c47710fe108496f83090fea21cc09188770e221bf4389849b23161b3c1ac8883080a156223bc87f0fea1f5421092df06121fcc9ab8e11090a21cc091928510ee2254716845500860d648c586731b26020424d4359867e23049d0860302d647c40fc81f71cc60f241ac8e4088430cfc3f9935710fe002445990752666282c37b85eb08421da430184c3241e35a2210d18b0ce6124a12eca1d23c10206339807d01021c1c5e4889119a220ec4178b40825321fc3fa80fb067e0c243f993571c22048c942887704ba36449d086030252126c38a88c1067e38b44488f6110764b1457381f902d504a612e88c10cc205d403b8d690842315c26183bb03a24b140758f44824721fc31c812924fa11dc96f8687137a03ec6ab92ed0cc2097409181a30e2e225408c81b30c2218fc5058507050222b67bc8010824735a431c812910fe11dc96f927d024621dc79f849b117a22b496248bd8d0e0e9c31c8129137a21fc23b92df01f649f412e88c10cc238ac0fc8e7b1c1a51d400888bd0dee1c8444a8a0b086a51ec82448bd83f223043c086bd2731048e43f863902521a1c4de80fb1c2249f423b92df0612355c976812304ba0aac37b870d141622b49628e2b002239ec14085fd0bc6023418348ad8cc2182425141239ad221fc93e82ab0e1a282c37b825d074e21cc29e8123107a224c21a8c570c061b84a1b41238fd221fc33082ab0e1a282c12e8747061201ec242887713b62d044178b91122225ac0f390fd02464b140228d00824738ac008812305011a1e094927d10fe11dc96f863910ee4b1c4de8e1101f6355c97687e904ba1d1c6c7868700f60cbc222849514ae224c89d831b107a0a5c4ed804517291a1e79f8d8f10ee1a1c6ee849a90ef20b44148b408d0f363c2db8f3f0cbf06e424d4477825249f431c887f0012282c343843508ca11dc23a846f0022171c45692ed0cbe1a0428385e7113622c4946918a8cbf4b1c330861110fe384407d865f0e1e18ec8a081a70daf22042484687915a229437b887f0012282c094927d0c724bb4330874f113a4b1c458918b0d86344c9628d690756386c1c3412990fe1a1c09492df076722941b192291cad04a609486870dae042c1c682691c221f1c1c380950a62141c31c853d0766042c1c68247070e0e3c43f92ed10ee4b143428d6890ef1fa433c8045052e44142a646d78dae1a1c09485310a0e18e443f8eff00220e341c2830901c23194081838f0faa1fc43fa92c525da384433c8045244e15340958f430b622f2c43b46d78d0e04a429885070c7221fc36b8eff00220e341c2830901c23194081838f0faa1fc43fa92c525da384433c8045244e15346138895025616c48ba887782fe126a1d9c3b311c221dc5d946d7825214bc343810b071a09a4708847d015e14c431c887f112a1bdc36b93c302d2282c06386fd019222f48c546d78d0e042c1c682691c220e1c1c78c27034640dc32fd2c72282295c44085b70cbd1a1e094853110fe10d492292c70dae004423b846d25be2db43fa87c71c2203ec343832f136222042474b6d8252491443f85310dae004423b92df038a073408584350a5e18e429e87cb04d209bc70880af018e032445e8bb311870edc46148bd8216192432881a30c5a0d8c43f87471f62238496292ed244e03dc48190c9184e22544bc87188daf04a4922843510fe0c24138847508d64b7c3e586878fea21fc07d92c714ae26c461388810b6e4dbc24d41d78dee21fc008873b25e904a6094927703ae462c3278093086a21fc3e98f791e024a0c34341d78126193c325872724a20c8c008412983ae462c094864f1ef21506393872b002104a63408e110c7221fc0eb918b01f644cc9768ceb1db64b1433c87e902524b1c02280e10216042409587d31ef2091c0088297220212342cb82871415075e43f81d722664bb20ebc129258e21fc34080fb1c2218e41b186730a824b7c0eb864f1ef2)) (q (ReplayFast.packedGroup 6 0x3b63f1854e81a721fc091928501024b1c14886f725e2309c046918b072a1ecc5fa88770936363c86781b5213649f424a8ccd069e0d34069821526ad034e01b8cbb17222484462896b04b643f43f482850a9a132c2a7408d81024b1c43f8123250a0e5443b80d3011a03b496f92f10a9237b41488a571126309c93e86f709360c2418d8011199a14c46ac40ed81a60f3c43f8081258e19a443b800914161b0c44183c305f21024076927d0df2184487487530d422f3468540ed81024b1c43f800902464a143348a0b0d86220c204839510ee03b437b86fb0dfe229424d84350252078424a8759065a0cbc2f588550fea3842094c87710fe002450580ed0dfe02049638123250a19a4361888308121bec24d80d3011a1bdc8858a1f0a62229421a83c30f921fd4708824d199a2f3480c40ed81a621fc0048081258e19a450586c302464a14441840907f602341ca88770ea21d4c2f581d9090e03b400881d70b8e14c42f4849b0f9215e43fa869f1c22218485940ed90ee0c24651849b02a2172435140d390fe048c9428081258e1d1c1ca914102521b0c5d0408d90fe048c94280810cd2023493e80d3258a040404b92c7175e4b7c076829114161bdc5fd852f2785034e43f8123250a0204334808d24fa068c963839510ee44fc0f09305175e4b7c9788c4514ae1254449831109350236963887f0a924b7c0048a0b0d861be4308914111061a8423983fb2115020604681a3010221fc09192850f66034c8c588c11b5e21444298e1101f6181448e8603068a4d5c41187e300ee287452e8a2925be0d648f08435089a4c148f88bb081a70234040887f0502034c96f800911660abc50588510dee1b0c75340d38da621fc0b18a0b0e8e0234069888302520fec1e4c45d1c01034e0468097010221fc091928501f60e6c1a392c510aa034c8c686070b823e020b1c28110fe048c94280ed8dfa1b0c6c98ee507a50236040812310ee21fc73d918b011a282c361816325be03b498283c90022171c210927d093e35a49ab84110bf6283c8e888551efe12a42d74421879200440408ca08793020473d918b050221fc0b192df011a282c19f830790aa17ac46342818cba19cc93e8ecf26ad058e4598c35192503b643f8123250a020473d918b011a27fc505408d810239ec0918009011a4c14076927d10fe002496f81630f9214c412ed0d5002104a643f8123250a4c141a5844d23161ecc094416390fe048c9429305069611348c587b301f604a6829812881db21fc96f918b17fa4a12046c009010239ec43f8123250a023422d80110b8e328493e816326ae17ec8178a0e811b35a400480811cf621fc091928508222e141f88167011a49f407680990b8e058c9ab91d10bf6251c2d7416390fe4b7c1e2918b093e1b641e940ed80221cfc19f82cd26f621542e08076811b32740b78ca127b5020643f8123250a1ecc3ea87f50fe6384407d808101da0c1c004808d25be0d6423b86f702c629745a083c90022171c210828104ba462c1e28fff24fa35a429884928793058c52e84770dee21fc09192850faa1fcc3fa8e1101f60c1c00492df06b203b43d981a304ba1134a04930482c711dc37b887f02464a143ea87f30fea384407d830700124b7c1ac80ed10e621dc41184d70346169424d87070e2a20ec8c5927d204223040f881631422156426081010791169643f800925be35a42ac9305089a0d2c2028fd28ab305b45c244d788ee1bdc43f8123250a1f543f987f51c2203ec040830700124b7c1ac808d01da21dc00885c708420a0424d918b258639cc2988d69260a124e20885af0fa511de43f8123250a1f543f987f51c2203ec040830700124b7c1ac808d01da21dc44888951c5a115498284771056208c41d935102ea35a42088b8507e205b4a508011273e05bc9ee80770bee16342e294a5286a364c8c5447790fe048c942830700124b7c3ea87f51c2203ec3f98081112a115444883590f66287452e84770022171c6564477860e21fc00492df02464a14716930501da05b45c28ab8860f03b443f87f326ae0204242887302464a1450583070022124c26b92df116641d4056900b0e7a4c148c5927d26023a4c23b44d7892602041838011034621fc50587f326ae21dc1558891094e126c5e585d91076354c5a044a780aa1b3c441817b0d461a8426b85d51016161c50e8f12892702041838011034621fc50580ed0faa1fd470880fb0fe64d5c091928510ee1bdc83a92df0dfa1c448c588c103e20d6424d86cf1ad2220c1fd8181030a130c260884d07761e0c962865119310d6682984530696224c982883d06b10c1e43f8a0b01da0c1c8c584930dee1bf483a92de89270c1c8c5887f0fe64d5c3398a0b0d860f0c2e380ed090a048c9428d9307a64b7c83a80ad0e764c1493e8477901e196c787882313b50f4e43b8ded0ec10c1e2e3887f141603b43f993570102048c94288771182402c96f83070556225422a849b0d9e220c0bd86a30d4215e4308910124f90c1e2fe809710fe282c09192850dee1c3493e8171220216942de877b0ca219fc9628d31172d03b643f8081024610d407680ad08ba4b7c00888950dee11dc4118307109e390c46085fd02e2440442b85a5094e16f43c043078fea21fc07d808101da02b4091928525be117400885c708ee10d444a842110ee) (ReplayFast.packedGroup 6 0x6cc9428d9507623aa493e41a780fe35ac15780f9249221fc040918b26ae19cc9f5887317ea069c411824f06164b7c18a8d93112a2e641e984351ffe433c4cb92850eae38f42f5801d096a214442a83f1068a0cfc25d8a1305c10c5615780f9249221fc040918b26ae19cc0d3830b25be208c127807f1ad64fac4398bf50dfa1c245058b99003a1b640ee88830eb206142f58855068e384407d8c988617020407c9357055e49248c5867310fe069c411824f105e21dc00488b314160c2c37b86ff0d164c147399353114210d423292850736095c617430b80fe02048c5800901f24d5c3398e3d11060fec45988730ea61d440e885eb157227344028850849f462c157807f1ad621fc299850f0bda4b7c3de80090bb638f43a841a780fe35ac15780f9249221fc040918b26ae19cc9f58bf5168220ac0b192df0012282c3618883049e069c04286fb2161093e5a082af01f2492443f808123164d5c0b192df0012282c361888307f622cc8dc91431c224a141a38d40834f2d0415780f9249221fc040918b26ae19cc0b192df0012282c3618883105601fc6b593eb17ea069c3b28752834f21fc040918b01f24d5c157924902c64b7c43b8009141622cc37b86ff0d16126c739930482c72d044158a55055e01fc6b58bf510ee14cc9738cdf191637148838dc10632142c8008c471ce624ea07cc08123160abc03f8d6b10fe14f40b192df034e093c3eb8b41142a2954728808b1b8a441c37e870901f24b1471c830b06320c546188ed9102d0c2e43b849b11d61b6482140f990fe093c03f91dd01f235a212dc683009a531468781ed1d7239a4008424f82c621fc96f853d0102462c24282af00fe35ac5fa887727d6022c1278b4114aa20ac6e28cdf220e322c384831920022354739895f08ae0172127c081231621fc0b192df055e022c29e8bf510ee208c4178a5d049e075c8678b930db20604441424f810219a48c541d7a1ee022c0eb8709172623ac36c89691c0d075e6c981d6834f058c43f92df0a7a02048c582af00fe35ac5fa88770cba0f140d38d931d5a0aac6728e9309364b9c867882f03af3eec3ab41a7810221fc0b192df078a0abc3eb887a82c702048c5807f1ad62fd443b887f0012282c0b1927d020b1be4361810482c722cc0b18c4f11660abc111889e82c702048c5887f0012282c36188b3055e1bdc0b185eb0bc2088c0d3927d023e0cfc44183fb1f4e130a0d3c6f70cba1d420b1c6f70102462c43f800914161b0c03f8d6b17ea21dc999811f24fa041644182f90209047e39d8cda820b1974308863b1e3609041e188630d42069c05d8cbb07ae49ca040c081020a1814356807f11820414302887f01021bdc439825b25bd04160408163258a4d5c33c808d03ae0d1c04086f726ae058c962867910fe023496f8895086a075c185930e811b1bdc157887f00121ca45058d3b24f90206460887f023e00247148a0b011a0204008903502090236157824f249221fc0b192c526ae047c460832d068e384407d8045011a0a5a127c87f023e00245058163258a230424282af00fe35ac5fa88770c0a232c6c58e1101f611cc19683450ce20a1c305824f10c61cb4942825106960a5c04f91d888e738a44608081002207c46a18104823f230408f81d726ae18147ed811f03ae4d5c302807f23ba21fc6b592df055e16147088163258a23044398671049e0d6423b825b84b611ca23bc8730e2611ce505801d10a110864158dc5220e4004645435980fe35ac15793eb17ea21dc24d8b9923722d02127c87f02ea01dc06784a30c12432493e8a0b0cf614da0ebc07f23ba21fc07d8d6b25be0abc2c28e1102c64b14460887310ee14f433c8045100a36d41968345067e32c414b824f10a20bdc2f586030bfa3b5c03b80110f4a05d40d19350823f23041a381d703e207dc1ac8c3926ae10d41a3887f25be058c157853d00a2441c98786030bfa01dc529811f15710d66140830b8c0623cc6b442af80fe4ca2140c347261d075e4608bf9086a21fc96f88c110e601fc5fa889511264b9c6d78823003a287452e8b4914161c4c18583fb12ea35a20b1c1630dee044c43f81d7141604a430286890e364b7c12dc60b0d9221dc448889505563f7434f81af0baa129c24d41d7918221cc03f801d0e4a1c84649416383f2044c460887300fe5264094801d02c60d144294163822604a4004887f25be4d5c336807f0aa62fd490387810efe180c33f807724fa1ccc97981750c123cfc08c8b9882534d5c336887f00fe35ac5fa8a0b050e1b2430590c910c6188c0c280b509de03445a08a5511f609fa046c2511bb102062fe8e8e80ff21fc6aa8081011a21fc03f92df231621fc0048a0b02461b248a041239162046e6bb901080ff0204963887f02464a141ca92f114ae01fa069c333092901fe040812325e221dc613807f00f201ec24d407f8102048c97892c710fe4a141ca80d3225601fa069c08102464bc49638c2710ee034c24d8d8f24fa3b3c336935681a7020409192f1112620f406993571d9e195c93e40d38a7a4c6a03fc87701024b1c0468bf5172225ac87e8911197631f4483887f02464a1414886f725e2309c449918b072a034c041807f20a620f418d831110c20d2c1a7834d168233342478495118a0564070888103ca046c075927d0e3226543529357099a))) (q (q (ReplayFast.packedGroup 6 0x453c7958def2122176c47a44778ca22abc55d8ab100122afc3d98aa707222a2c51a89b313f22ae441e883b1d9e2ab402287e9112a492c8ba909f11aa23d44af81e11d6604b424885ef25b911ce44683d79f32224a1accc7318290c2e80a872e855f21b456a411d8d9219ba07cc86d164101fe769889e80bf21fc6aa801f803e020496382af00fe35ac5fa887710fe017c96f8009141603e41858e1101f647749f583d706b21b243058671050e304c311862510c60be465d8065120e262c4aa9097099a1c14279820b1f56208c08e85d510890d6607c83d710fe017c96f800914162fd41ac84578d9240621ebc87700f201ec03e849a86b321fc02f92df0cd2195c8c588f924f90c2e185918b0cd221fc02f92df0012282c185918b0d8603e45fa887706b20f5c22b86ff0df6126c03d901887af020443f805f25be0024505830b23161b0c1eb846f22810f5e040887f00be4b7c0048a0b0616462c6b48359258a0ef41eb801f26ae0134354880300fe35ac5fa88771dbe11c4082801124fa17ec292857488af020443f805f25be0024505830b23161b0c441914107f60fcc0a88fdc87af0c2c8c5835907ae4b121acc87f00be4b7c0048a0b0d8602049638d130dfe0d621ebc87f00be4b7c0048a0b0616462c361801f26ae200c02686830e3a49f21acc87f00be4b7c0048a0b0d8603e404092c7003e2fd443b83a103c2344c37d849b00f61d6479b8fba8617007c9ab880310fe017c96f86051162214207cc87f00be4b7c0048a0b01024424963405f81024b1c439801f26ae0abc03f8d6b10fe017c3ea801d100616145058e11024244241ac405f803e4d5c1eb918b0c0a020496382af00fe35ac43f805f1c2203ec8ee830b0b0a0d6422390cf2206125202fc3d723160204963805f074203e496243d7855e02049638c8510ee022c1e994b109350f4e2238dea80bf0abc04092c7190a01fc6b58bf510ee017c3eb8b4114aa4b9c41591071b8a34d4223830b1976126c80089270ba6521c618430b810206e4963405f84fa0abc04092c7190a01fc6b5887727d616141e984470616126c962805f00aa10240ed850c87a70abc04092c7190a2fd443b812514ae44ac5c8849b12620f1686780d286170c2c6b48081258e01fc6b582af0b0a321400f935710ee4bc4223808d093652c48c5430b877a35a2094c5210a4a013432880fd0296053406a81ef045e31dc67040f9803e4d5c04092c710fe0e3c1ca92851ad2023602682bb0c0a1a24704857709b60354a32814a808f1cac758401f90fe355c976866d011a007c43f92df008e01fc6ab92ed01024b1c1578129088e433c4499107112a394438987091416462c07c92c51d2a303c24884ef049f220431140f9803e01fc43f92df1aae4bb404092c70252111c4498e51105e0abc88383a114ae03e2094c2af01024b1c43f8d5725da007c96f8c850a7a01fc2a98d6b0a6621dc32f408d803e21fc96f80470a7a01fc6ab92ed0aa6020496382af1ad62fd443b927d0cc214447df88631e3227143c981a725e6322c6c78d2f1bce2dcc05d89371192162427384d8803f011c29e807f10fe355c976855301024b1c1578d6b10ee0024505801f231622c4094927d0cc2144443189c517b6069c6978cb3011a0db405d870f1142126c65284350812076c1d084908253007c47c918a803f21fc0048a0b00fe355c9768081258e35ac5fa88770ce61b0c082927d11060f0c204901901024b1c43f8d5725da14f403f85530ce61b0c1578d6b10ee0e840f0801f1a2617b437b86ff049d011e43f80470251093e95e849b034f1f0418d87bc808f01fc6b582af10fe355c976853d0aa60204963804727d62fd443b8533061632140d3888305f2102424d8079088e108444a80f90dee52cc9628fb12315069e43f8881034e1d1c97241a790fe355c97682af0a7a01fc2a98d6b01024b1c0238533049e282c4408c8506164fac316918b1d2a4b141d081a7232623d418ac44726dd011e29e807f10fe355c976855301024b1c1578d6b17ea49f433085110c22184c30a8a0b001227149f5805b0f824b7c18d8e510a66363c41790bf199e2e4c477897b0812236c441804707421402094d2df001204a2185c081258e21fc6ab92ed0a7a01fc2a99285072a21841578d6b10ee4bc42998cc32136414c52b912b26a5093e04092c710ee1b3c34c82ab112a111c24d41a790fe355c976867901024b1c440853d00fe154c8c98d6b055e4fac5fa8533112220d49738895105e111c07c850103b6061c64c41298c16282a07cc2af0a7a01fc43f8d5725da154c6b58081258e0e8429993eb0cf22fd443b8a5d16822e445c990f71262111c0ea889514461252040c87f1c4a0abc03f8d6b17ea21dc43f80812316093c37b80f9001222cc50588a1020a088c627927c81f3093c09485db055e03e443f808123164d5c339807f10ee4b7c72890f70e12126c36c888302c706146a74129849e069c03f8d6b055e03e4924887f0102462c9ab93eb090a21dc3df87bd0a1e04a496f816321ee1c244498823105e126c52e8e73188e017448d887d225d093e0d380f9049e04a60048128849f0abc07c924910fe4d5c03f8d6b25be14cc15780f9249221fc040918b26ae19cc6c992df02c601fc6b593eb17ea2e640d392c5055e03e443f808123164d5c44a8ded086a) (ReplayFast.packedGroup 6 0x232c09580b10c6a23143de8c8b13061e1c418406d923a01e403d805700fa015402c82b319920edc53087df112610d4051809f052e094451c824714922484516867100d9248604e8a3480db01e403d805700fa015402c82b31992028c04f83b714c21f7c14b82511472091c050806d0255247648e828d851a299248eca69076e298451a891d07320e7c1d18a39148228b463188b30206324407090391491247651a8a6900f201ec02b807d00aa01641598cc9076e29843ef80a3013e028414b824704a228e451f8a41232612541fd8401086a28f41c2838d18a60eac07089c9145a3094095867714a123e635f875891c321ac53242b3856628d2465c09f01420e8c09642b385661fc44368a648fe321bc02f42b3851a299451a82b310d2298477d87f10cae19b4524866b14891fc651a886f051a299415987f1119609f44348a611df6028c04f80a50f961f244608985048e141c171920f00ee0a5c2a68d0d03ee0e3c8e08a4512fa252426048cb919622f645e8a60919728d43f288c68fe328d43f888c790de29523f8c0a3148222f4530839f013e1f9415987f0917b21a451a47f1852e091c3e5437b90362064429885105c60c7c2ee85b9069200445f980771116064c5d3837a85671fcc02b805900f201ec03e805505524d443f88a610faa0acc52248a38cae292244fcb5b2616530243ecfab0496316c2ec851890f743643a94877877638ca427c66916791b3e42786cf0d9a239a427c883081220b4473484da352017a409c5fd108d1f360a281490d12014a3b2c03d00211d86711872e8e5b1e1c58c471b91621aa2378c43521111b6643f86c18aae220a356c37b10351aa685590108d471fa42a544cf899e3bb234cc33f118207e46b884c48d172d6c3648a6913ce40620cecb5b0d7a32dc35b86bd0d162c8c33786bd033a035403b85c30b7a1a64a1c8b128d333f3c5ac866d186d1a2e7e78b5920ce03243374687813a34b4754466f86c2197e437823e8cb719c4544465395ae0e64552463f84920dd200ec6830ade15dc294801c8c730f2c06346139bf2073a2fbc6ff1fc5174628c85d10bae1a7a2f7c78d1cf917b646988e3121a233426690968b83040c1c682710b8200422e4d41f28260e1a2e0c67f008d108641484208b5f206c16792b28b4b110c60e457b8bfe13ec2bb45599b06194c2718751212a3e3a2a9d38310a90cc6198881a8a9f07841ce812a8a6f07c4531450d87e211b423580108a03026404a874481cb03a40728b748893112491d44e781aa031a26bc89d22da226a25dcaf30d862bfa257c1031d52444c16e94451fea1794410449b9292507c008449389d61e9a23bc0d7018d11ce09088eb213e3f921c8c6f90e0612ba198d0a922f2215208dcaa715560e4454583b715760cc455b82510fbe126c558811b157e3e642398493266230749b88ab3155e217c8a790510f820ddc8768d5a8237126c5588477157a0edc1988a6f154e2a2c55b8aab140a2aa408d8abb15562acc35f8d1309531bdc5d6449f8d7e344a24dc331156e0edc55d8aa715560e445458009157e2aac7cc87df154e0944537937110be0a443e083770dee141c07080eb0c9e2aba23bca8b076e0cc455b8aa714de2aac1c88a05155211dc5588009157e11cc99882910dee219a23bcaab1576094451a89b308ee2abc33280eb0c2218f47988d6e88ef2aac55d84770dee127c1488abe88ef2aec23b80e10fbe094424d837110be2fb43e0449b886a22947794477955609441bb84351de6127c4524331876e2aec5378aa715560e445458a35136627e41988477157a126c55784a9157e3e648ef91fb052232bc0908c2714ae44ec37b8ab3097603841b9837710c20d3c12688e516e624345c888c902b21b342bd86a4897728d44d989f9132a047455644a9866211dc55e9161155629bc1db8abb066211dc55e8aa70722126c557849f0976038425444bba2162ebc7d7801089532aac55d8abd09362abc24f910b114a2ebc21a8011094f0ddc1238e14893f1bdc3948ab30d86344a24dc66501d6184431e880f0d1a412428386f715662afc24d84351145126e0758c4306ed11de19883b7157629bc5558aa708ee2abc5da8aa909362afc7cc8c1c8937126c559811b9152046a24dcaaf01d637a467e447786620edc55d8a6f154e2aac1c88a8b08ee2afc23984930ce22aac55f8f990c5a28d44fc8c27112a04847678aad008a1fa4925849b048e0c6c5f5897a893701145558a35136627e414b832f1bb63ee2249ccaf155511de5378a35136627e49408bad114e2acc627889d0dee1cf490a8da314a62ae455491a91af62ad41248d130e6e1b043628ec313d10cc61db8aa715560e445458ab106622a9c53780eb157619940048abf08e62aac7cc8a35136627e437891df06ee21841a78247063630846c8863d16e6141c46487cd1fe6531c5564331876e2aec5458aa715560e445588009157e3e645378a35136627e455787e723be11dc24d8ab31fb23db41988ecf09262ab224dc71f1876038453383732806453a249c04503c23db4095812d0922389c19780e301ce0614785447795160edc5558ab100122afc5578aa7072211cc7cc87b314de28d44fc865108ee201c7678aad008a124c0f08f6d0256389c19780e71959124e5588aaf00122afc5538a3513f22acc38f881b265e)) (q (ReplayFast.packedGroup 6 0xaac1b58fc0814735b475a847e81432bac1438ade813f195c3368b02811f37a4559407d85ba0b540b4815f0b2601da03dc095012e143468e407990ca52ea036d18f103101664348ab080971b6c742402180aa00847d1804a80af1afc6b94055917a0a3402b805900f201ec03e805505524d449ad824b013e091c07b8a3901422904047809f00da03dc727905104f50286125809f048e01b407b8f8b147235ec8c981251baa28f2036c24b013e091c07b8a39014202940368a411af61d540928a3d14d2293421a8123014618d4452406d813e091c07b8a39049601b4047ca3d146630bc3788a6880db01b451887f5068e07ac3e4809f04c6099c5b191f100ee08a452882a11492327491c808f08ba07a45ec8612845323040fb885914c60a5a051c09f00da28c4133824701ee28e412580a3014208a421a8495185e290422f8a3c8453027c44e88a511524a0c32e8a5081db17f4707877a813f027c1148a4500da28c433680ed2512295214bc5fd0021027e1148a450cda01e403d805700fa015402c8cc9052e294407b8a3905361f3c5348123147a027c21a8437057a290204fc0f714720a5c52887cf14d2048c51e834b0e9229243948229148a1f74052809f049615342838d5906e51f3e14b8a5100da28c43aa825314810af6114829714a201b4518829f068e014415e83b914690a6e03c807b00ae01f402a8059045229140368a310ffa0a6a3a4c229148a1984316806d1462027c03e807b00f2016402a80a500ae228c9a887e30e92153428387ce914708a4522866100da28c404f80a5114615343ee928914b1228e0368a310a0e144492d8a58852f08a45228673052e295405280a10eb21b4c470429784520a5a32eca490543197415044cba4360042114c4cb148208a45288755149a0284052866911f11d5607b8755147108a652080f7147208a4534875588860492114ca410eaa2994125822917391d5607b8a390496028c05084951cce10d42218a3d14d222c46bb900a8c6b1bdc5328a510d861d52265c28d00da28c46c58efa824b092c09243c3811e01da159c6c919e508a621a812481ef28d40368a3100fa01ec03c805900aa015c1e180f70452290411b8a4510de0a6e0769350845301b451883a9078603dc1598a510496028c05080a50eae125421a86851492452c11440f7918e0f0c14b853d0536294451683c3049601b4518809f00fa01ec03c80590142015402b812d0256032c0708c4919921f5c07b8a4905433a4c37c82298e06293207bc07900f6015c03e805500b201b451880e1189233241b189eb134618b407b8bf112022414123891b1e2a24f462d8519000e132c11487a685370f0c03e807b00f2016402a8057054221bc9a880ed148a19ec14d810b230a228a076c09f014a13bc07642a1919628b41e1824b013e0284a3c829b945a0f0c0368a310752092c04f80a1025a032431a836117e20a6c1508db08c6b092c1e183fb0c6a464c52048cb945a0f0c125806d1462027c05088cb28f23122465ca45078601f403d807900b2015402b8cc90fba1d22451c24b00da28c4008922d086a25240928a4087870f0c3388a2c8787228c0368a3107520d64a14424b946a092c4368a6514a219a4369824b07862942125c06d1462092c51c839b072a28d45168a41068e230443b84d5855a483a125c24b09aa28b41d08a350c6a2902409c7fd195518d60368a31068e362c52280510c6a1f543ee8ca914b118d60368a311b16291403e807b00f2016402a80571fce21bc277935089ab092c1c78a3505670acc14b88c6856701b4518880300da02345184297948a1f8c26a424b871e01b4518824b14820e841ca8a2d147228d41ac88a28497092c3368a44849701b4518824b14720e6c51a82371459092e32b8a4900da28c43388a2d009a3f0a036c3b714c2092c52486570496292448e80a1014a01b452887030ead01b61db8a6100da0e8c516807900f6015c03e805500b20acc66487df049628d41cf8a4110da29943a4868903f2400c35e88c1071e0a5c21a8cb709810a5e12583b714c201b41d18a2d073e290448e807900f6015c03e805500b20acc66487df11821d2444a86f72931092e1db8a6100da0e8c516839f14820e6451c8a35123a1a1444b843510da299444a86f71df619fc409406d80f201ec02b807d00aa01641598cc9076e29843ef80a3013e028414b824704a228e40368a2d0c6a290424a843504960e3231ac07900f6015c03e805500b20acc66480a3013e0edc53087df052e094451c8635074e28d231ac06d145a01e403d805700fa015402c82b31992028c04f83b714c21f7c14b82511472091c0508389049703848d1406d80f201ec02b807d00aa01641598cc90146027c1db8a610fbe0a5c1288a39048e01b44908a4880db24741db8a6100f201ec02b807d00aa01641598cc90fbe01b444a86f70142028c24a8a410c5a1c0c31a8a5080db01e403d805700fa015402c82b31992028c04f83b714c21f7c48e829700da1eec1288a39048e223c4908fd1149101b603c807b00ae01f402a805905663324051809f076e29843ef891d052e094451c8247112601b41258a2c8c6b2304a4c86570e91092e21a9411146901b603c807b00ae01f402a8059056633241db8a610fbe247403691451122028c04f8297049627ac05089a30cca) (ReplayFast.packedGroup 6 0x60443d418780aa00cc47588f71a5105de12682571539044602a84850226002405083fb1166155c4398b5d0982074445086f7034a05dc3a98b25139e406200cc8b300120eec2088c0508be044447684bf03da0d1400c801701aa19ba050c5570142220c7de817780aa00cc2ab887316ba14ec5978aa31642278c0bb8b3a82231044783408184520444092801f046e0eec089853d10e62d7412f886d030e02049e5856907de1e5402a803320a6364481f8f3f0c1231e43cb878f11aa23bc4af84d111990fbe2b493cb10e62d744308c2109e60fbc59d44f390c21c0c628836b0c750fbe02a8033069e0d344308d9110e62d740898c790dba0fbc229836b11d62dcc31e88f701a2112a1f7c05500660d3c430887316ba044c449883d213e23dc43780d10a36189a040c87316ba0fbc430834b0c4a0324279836110de010ca5083f1086a225404092d089e70fec20884b591062baa0c3c87316ba14f40c383fb241e10442ca84b511060fbc1a58aea896b1af49fd834b089a38b41f086f702a21aca0c3c53d10e62d7425a850d27963cfc6c88c790c1221bc0c386270b6613cc1a593fb0792146c18482ab00221bdc70c451b80aa00cc1a7834d11de2dcc67b844b09d64e52279c05500663cfc6c88c790c12414c81f84cf11d623545b9894f12be13cc78a878709a303bc7eb418780aa00cc43793cb10e62d7479f8d910c1203240c3836129421344829903f11d6235447788f712be248c06880051e7203bc961863d06ea36e450d851a89a30d2c9fd83c909a1143643783ef10c20d2c312804301920f241b094a109a30fc422d8e0b002112d64398b5d0d7a3f7c43783ef10c20d2c312804301923d641b043ef8066015484d905307de2c5c59d89cf1e7e41f4441949d25690fbe02a803320a6426c77288eb11de2dcc4a7890307de271c54a84b50c1e3c3407a863e896b188c82284cf23350fbe02a803320a6426c77288eb129e40fc4da860918f233cc38184d120be0294279425f822614f4436805516462cf44f3887316ba12147a58b5b26aa220ca4e83ef05f216d45c88e8912d621ea114c111024a044c4398b5d04522cc4436868a8453044c242886d006621cc5ae853b1ce2155c44a82ab08aa08a45978b2116763f7461082af04be05e4665422980aa075c59289cf08ad075e01982ab1b2634120d2cadf034a2b820bbcf8520fe05dc2e54111918204420cec0550cae31e431a41118776143443686f10bfe075c11484b503ae0eec286886d0de217fc6fe81f90d121e0c37b85bd0d7a01d4092801f046e1fcc40c87330192052407081cb02220674751804283af0eec0eb886d0de217fc0fc86890f061bdc6fe85bd0d7a08dc20884c108ba004450788510ff6184c06488190e67419c5918b1b1b8a2c72378c689241e14340fc82370776181480182290de621bc06c86128d473a8c56f865720911436286949a8cbb419c590461386c20524a5092ab07ed16be1ef83e702f63d1a286c3bb0e421c940eb8010884b116c1f8831f0979075e3028698824b0154019801f046e0eec2428a8d10da2b5421281d70b5e04940048ad70c261bdc38f8891112a0aac563937501ee143451b811900b918d682d91d88a1b01540198883080a0be41fd89b7158e4dd407b90671e7e41f408c80c91d3e2e441b0889316e6088477741259592184c02a81d710da2b542d788830c1626dc24286f70a1a1a7c3508ad7024a1d0a309d49b03ad16be0eb868903f21af48014425846e2a343f2928e83af21b456a8237151a12145c38055159619a44db811308ae2b240048ad711063b944378acd105a075c5638bb712b90abe30586bf1dc1007e00f83990c2608dc1dd8425055e2b24436839915962b545c385ae83af015401982f9136e14f45668ecf159e472c0eb90cf1ae916be334886f1cb616bca50881a8b5f382c1b091c1019216bc312908f26ea1cd425242af80aa007c1cc8613159619a44db811308ae0aba212c01f0732109456a861307f62e1c44146139182007c1cc868910da2b541548ad7077607e4a4c86f72006428c68c84c085530eec154450d916a0eec0fc872f08ce13041fd920f0bfe42847fe42a9916a07e43b0949884531a240fc88c1108e1a6426081e90e5e4d3c0e68744803f08dc00f86510cd22a641dd8657152a07a630288470d32150200fc237291608a443782a9046e2a6c54681e9003e3b3c7278f6b221e2a3a154c2371536044c54e91db0f0e0aa40048aa50b0a07a401980551536002455289af11060be400f904b1c9e068c547840517250aa602a89af0a1908a611b822910de0eec154886d15460d84a508a9b1046206c54f450d88ae2a5a154c86f046e032406a886d15460aa48648a96855308dc4368aa31a4e007a114c237084a2a8c1fd888303d31af43698a99007307e462e40379c520042019c037143207a44fa850d057a281c11483b7144219b40198039055114361db873314410f56715922283d30edc510873313f200cc01b8a19076e288401c8ecf140e19b40f486a2857b1fdc62641e989de07a2154c7e31e210a861d884651d510a6e44d889d2052047a146c7271f6109ee1da8c728497181484e4037876e288401b80391b0208a64fc81e990de28520afc4cd12a224dc2c3882309e504961ea889481ef195c56340a580aa33f40778f3f112a)))) (q (q (q (ReplayFast.packedGroup 6 0x1548ea4569806601548ab406b80aa01aa2b0c0550066325a0bec03300aa05f228dc0331d8514360199046805b00cc02a802c875b015401983ac89e700cc4e044d180aa311a25ec05519cd12de02a9000895700cc78644a580663b22234c0551d95119e0198f14884b01540198ee687df00cc02a8f62879301540198e9e872300cc02a8f3486bb00cc665433780663d42195c03300aa3a2a193c033119d0bf601988c885d700cc46642cd80662312154c03300aa2dca13cc03300aa23ba13bc055006623aa12fc03300aa235211fc03300aa2392043c03300aa021a11ac05511a508ce02a88e680cb0154032422d80aa238a114c0551721087e02a8cba83d30154667418f80aa2dda0c3caf507222bc209fd4271d762a6a09bc66d161104c64118b45295e27843d3412f90ae35c41a44125871243041c24111a78a2ba205ed3b7169d02065ac8f1d15d100761dd8081003a007e34181e8803b02f4208920f07f60204436801d0aae1a0c092801f046e0eec437835d008608b41a58ecf0222052c070888306ea2a8c1288b4c82230fec34181130c023b3c097801102220cfc09b84b70c96158442c412f80863fe47f886f7110638b45ad41118c5a0044114821f04be191205ec01d01021a0c3168125003e08dc1dd8113022204bc1b081870a0e14a4292886f031e04fc0988649045237e439e80bc845300443a0821f9166388a0c7c073043e19240a681ed0e820044459833f031d087e283862d0226040432181c3002238a465180bc830f0eec0978361022202044368683046e061c322864b0dee04c411481a510de3c0c300856f0b761fcc83d843504f2087c40c8327023e4bd2114c4f5252215ba097c11100ea08dc32f823504360864114835f022201cc00e886d01021a0c3168125003e08dc1dd8113045a04bc4f9811e845b07b408081488453086c11a811100e6007404086830c5a049400f8237022619142528ff11702141c00b801107ee38a405e417788b60fd201bc8b3189e00da097c205002e0fdc3a085e5287620841544111803a0204341811102ee04bc116823303da1d041148e68846704bc04086830c9608b40978081003a04440bb8683046e0eec08087411cd21784098856d06c208fc1dd8361003a01c418082fd038612f41fb934e845b04bc0508080825f020400e81770d06049400f82370776141c29485210a4a08b413b81f300ee192409783cb04660d8213bc62d0776044c43780bd0c9204042128010845b0eec3a0864303da07340a484bd01b2307a0bbc3bb02ee047c233827703e601dc19b822c84ef047c23383bb1166130211fc86f014f029c11f41778d06191425282cc82230204341811103e607b403b817704ee1914166c525006d09de0f980770776047c19b8467045b22cc25f417783da0074040862d024a007c11b83bb02261fcc3fd834502ee12fc11687410022028422d825f8a0e02f2116c525267202820bbc3450ff61fcc00f80810faa00740f68683024a08dc1dd8113095605dc05086f70e8217940c382fd103a35ac11683f1222908b61a58e2d0d6e218a0c3c18706c105de3fd87f30c5a141c29280bd002208b416682770655044604086830776044429085250ac206940a6814f020203640088077066e08cc97484bc8223007443680810d0619141dd81130dee044408f846720f5044683d8435112a2cc459e86690d15007643994c7077600740bb920f01021a0c436811105d6097c0d283c90022191437b833f097a10d40048d2710de4bd21e4c6830e62191212fc0810d0621b4004801d02ee483c08882eb0c5a049400f82370776044c00d820510de3134281856d04be412c15442eb82021cd432642a9a3ba445405c92de84bf0f2421285fb0021044600480810c5a049400f82370226141c294886f017a0f240884177803a05da0d2c0d5079605220bbc07501021a0c1dd8873298e18040bb8411079210940888bbf0ada170ca20417781023b3c3008873298e002404086830c5a049400f82370776044c0bb8149034a15b4283886f0179069603988750b76170c35c41778c0221cca6380090d0618b4089886f017a141c2ba81310c9502f602a803323ba334c05e834b170638b422680b92136176c0018e8a817b2b94571898f151d02e602a803306962e0c716844d1d46414c84d85db1d16021c05e80b9125a218c6cd83e705d63c9200ec86d10e600240408683024a08dca638177034a141c294801d025e21bc8ee8cd30c92357c021401d83da02042928011067e148443994c703e61a0c1dd801d241e01dc1b082330796156c0a5401d810214a42838873298e05dc0f98683024a08dc300825f0dee192409b801d0b76170c99e425f801221bc02191dd1c5a334a0d2d4c702ee1a0c0d286010aea08a609b864a834b07cc34183bb241e1bd403b81a506c208cc325813710ea0f2c72e8572834b1a0c0c3c12f0c9505de0f6811102ee2efc0504177882208dc1dd845b19460fc416682db05ae4aec337816f027e4a4a088c4110a421494008845b19460fc416b816e81431a0c322408190da007c0928081001208dc1dd8113090a14f443982a916ba155c00c80a1022210d42338469002205dc56f8ae115ba1be40d24177806601542e3887316ba14ec29e834b185e0dcc12391d1238a3e4c83f80ef02ee23ac4b4818700c2) (ReplayFast.packedGroup 6 0x8ac1058d2a8a3b0164596838f073e0e5454b835915910bd628e8ab0849f20b402c8b2d08120e5417a89cb043e23fc12788610c12183c29d84a5040e0dc41ba904d086a11045988c2501ea44e4592906b1a25093e3d2824e96eb3cfc13b4b73969e00245944b6d81e20dcc58ec1b719f92a7e31393c701a129a6610907d1189299660e8aae94c72e2c772805c83af2e2c0eb4a618fba345a52ec6c31d4a041252cc78718b6069c4c543379b261d4444183370b6215ba52ac90902f129463f58850842729b41094a4d910606e417c85b5117925d612b843f06e123ce36489cb0db608a20d4c441035212423e2c9c1164d06fe2fe8603118223cc9078975037e07dc52987c48abb21447ed855d00ee163c2f44a3d8cf628f20ffc68b043e08a444988a9122207fa524c251199929161d18edc948307e41d5841108b223042604a3d8a521fcc6748ba50212192a51cca7b15be0e6ca05844d069628de84888b4946b0e5422190650521090637c82409463393c5d448818ce20e846c78f3f19e609dc34588810556224c454848e8d8f15f4363869e945b0e9c30185fd1292315a514cfe112a9288e1a394e0944318640c74a1f82423fb413b400ba71a002a50ec0b106e5286e40d917910ad28660f780ff0299285600885fd0e4e45a2509cca115060042508c153064f034419388fc9417009c011862880ff35dc627811f00fd281e914811e93f349dc32741af8dfa2254155808b0d4206bc02e49f5905e087a0bcc0b302f205624f9c75303c2115a4f5c4050791080e35f8cf4832b065410149e982d20fca4edc4f10d8e33ca4e6c12105560aa23d4c2610f51260659d85571ae5244e48981e48c832f2c13b8640922708fc48949798bce0e240e68a52924f02c43ca4917903616a619285a88433086413a454f808a153a434c191038504b60228439051e04b2406d14309791b5e58394971669149e2958daa8a33200c300857685973e2c40d429d846624ca147c90304f10a2e29385fb0ae90a16734829d0e7e07040a6406380c602165988059165a0e7c04284471b1e433c36b8059165a0e7c223913b139606e458a8ab1112a06d486784910802147411a88fd043e249c37b84951126020c4348ac9051e217443084a51f6229ec8ba828b050a085c40682ca851f272c11a88fd00ca262411489590466189414790451fd6218a147cb1500b22cb442f80b511d20344003820f041645d4912828f160a14643e08ecf165121a61cf849523be0ddc1b984a5050a0d3c312812b01a1147641689c480c70164596839f03721d1c5988b151396018c38c86b7130225e41978c85088a245c4ad8b292276125403281e51d9e2c142d887e90a39018e0dc8b3113960aac13b8ab1139a018c43489c4939b272c47089c590de2c9a4e0c86f15610236401808c87a32bcc0fc83bb165e2a5c02c8b2d16620f44564801d160a014c277866d105a1a8c33f814f019218ac31386dd10ba1834307802d225d1a8e02c8b2d160a19b42778a97073207e41dd89cb162a14ec94a8d910c4e1af405280c90dee1f3470980e10bfa180c351920f18ae200429f43d180b22cb457981f906c638341e88b0500a613bc3368fc3252a2c5429d86bd0c4e03243e680e101fe18ec00886f70bfa384a1e8c059165a2bcc0fc801f191a1a248018b150a761bdc35e8f3f0cae046482288950556220c1e8805c936b21b45584537a61e17f43018537002126c64118b268ccf199c67a49a38ec2087a4cbca091da9265644e90c71031263e04c80950e7d262e13c88bf924609620a3c1ef117e051a4bdc397174525ce454821e92ab2fcc6cc412d83c20e742a79233025925463f990fe929f1bdc3598e70928f042488949219242161a49ec0991c3d24ee237940518a5248649b82a886ff0dfc063491d8a0e0432020c4750081246e650916f002124667958abe92032ccc53f8e391a0d23e604c83af1292306247aca810cca2c6a477d111194523b65ac8b4725522d3a475c82b1052087a473cb39163e4fcc37c80091659239673a8aba91c7077c0ec90ef043d238641781b9043d2356169807691a70bac13c45938b262062467cb2919662c12466caaf0c222ac2396c72d1635232e12880eb072e1b3c1ba845508a60d341a784bd0c791d0e350869f1c5a1d0a464c2cd043d231e5e282f7108d231613b821e8d9f03ac1cb8376806700cc67b40a58066029202ac0550d9d22f602a8fca8bdb00cc02a85ec88af015422b40e580660154072442180aa108245ac03300aa429a317c03300aa18ba239c03300aa11ca454c05500663cba02ec03300aa0172451c05500662e4a014c03300aa00a2450c055203121ce019805520b1112e019844a8e73015439c45f5806601542fa48698066015489e411d8066015408e470580660154382435b80aa00cc1ad486580660154812474380aa1d0a42cc0551f6d211e02a923e84ff015413f47cf80aa48423cac05519491d860198cd88eab015475f4749806633523a2c055006631aa3a0c05512e51cf602a9078866b00cc19a473380662462378c03300aa3a3235bc055006623d2345c03300aa494a32fc055006652ca31fc055006625ea31ac05500664782309c055006647f22ffc05500664a920abc03300aa055a2f2c0332059172e0198055213d16ce01980551da115be02a91d88adb)) (q (ReplayFast.packedGroup 6 0x14fa014c8c100521aa4598402980522b245168281147200a456483d1091629ec54b8059165a0d640bf8747139621bc5938227160a270458a853b1a3e527483e822b061e20bc534422787a2122c53d8a97139613bc24c882d0c4e4f1c03780cb12d225ac2f2822905ee1e9a0bfc059165a05fc1a3884c83cf0d1c1dc84be82ff2a5c3f289c480530d8c4608a3906b201645968747172200a40bf887714f6187498785eb0c0a2c140288679037e2a5c022854d0a0e14dc40081d10eee1da409580e10c9a280a0bfd20f0c064c3a014c059165a28e41ac8b91094e23043a389cb065a0d1c54b88cb160a0dbc1138b150cc205fc53d86a30a762c9c5288b29119e478c014417f80b22cb43308485008a2914075824d0256489c0bf81e716ea243a1b7c3471196014c19f834514720d6446087470bfa180c008920f00ee07c47948a5f0c39089e19f85410c5a232c5828347152e0cb402c8b2d14720d645c884a7090a1d1c4e5916914f619e46588045148a091c1268251116a2ca41b7812b244e46a40bf8b2703ce089c4888b93905a08a2465c347152e0cfc1a28b911182181446585410cf63b3c3c18b2903ee07c46b1807700222cac2c785250bd1232e02c8b2d14720d641b1801d14f618141a38a971182272c58a866510a21fcc3fd8b29164e2f9c4654b919182016459687d5109a0d1c54b87e921fe2c12426c7d51b69129e51c8455112a06d40d183591d460ddc56f8247109a129c008845b05b65172426cb2b220e213459444a79472115444a86f71b222c542fe916914f602640da83591d462b7c1bb88c1094e2ca41288a9717030d1c29b44a79b22039c2538b1496ef38546759277133928e64368b2e9383270433d8461129215047f849c1945a28f459483a700b22cb41c28bff13da315c123810b00ea2ef44e08b2b106a4aa44e249c1903a4c3c2c783210021187656f8059165a28e41a590528a3b21fc4e58b250aae0cda24cc3d100b22cb428e849908ca2cc224cc435008a0d6424c9175112914763f483a7070a2ffc12380e11a7a489c11080c90c3a32dc1b04499808a016459687e90c1e1834430848506b2272c21a8459184e224c56f8eeb1eca09e419a82eb1962081c522448b80b22cb454b848b160a1fa424c885d0a7602740818685048e38ac63184351662225437b864f246a141c3e08b288933122c58283d10932188c27789c489331264245805300b20e9c43f86bd0aae07e43b18fc3166223045169437234e130224cc059165a0d641e8848b160a045c54b87e900a6272c1fd849911062c9435e86dd0ec63f0c5988b151e7e04641158a2d286e0c3c37b8a6904be22445008fb4891727042458cb70a39270629d8c75112d14761e883a709161894064836110de2c9ca50882310362caa245c87f0d7a00e42ab43d180b22cb433489c116490d662458ab100b22cb41ac8ac9072a0e6c1cc8af314f62a5c0fc92d3241e180c1e8435989162ac428e89c106b227124e0c059165a195c3368671162a2c142898a7a86b314742458ab100b22cb41ac83a3145a0f4654b8347261e122a1acc51d10fe122c5588a7b06b21d8c24288c107a10d6653d851d090a0d8c2458ab1071e0164596827d06b208dc1d28b150a762c144a084ef26aa4f1c41788f28a3b270456f848b15620e3c02c8b2d13962bcc1cf83a1152e29ec28e8b150a76195c4378b27011a2c1427787e326aa4f1c36d85ef137a39fc46349c195622714558848b13820e3c02c8b2d16ee29ec1d0839b15e62b2420884591182320a5bbcab10916270402c8b2d17022b241ca8b7715e52e060898ab10916270413e8747071e016459689cb06b22c5429d8657011a2c1427787e326aa4f1c36d882f04523e525bbc1f908224b4a4e0c059165a2a5c1d1839f073229ec5798a411591122e558838f00b22cb4592848b152e0e8c1cf839914f62bcc56489c100323ddc5988e7112ba2c524e0c9c1164e2ac42458059165a2a5c1d1839915920e3c43f8557164a19a43f2849916ee13bc582879d09d620b44178a7b13962b7c739821f0e9208142f7853b1d9e1a1a245cab1138a2ac41c78059165a122c3f187d7160a2ca45c0901b15912e0602c8b2d072a0e6c579823714f5122e02c8b2d164a19a443f85571562272c5c0882f105a220c1c783fb0812122c5bb806509de25bc43d4b8195e620b44178b2500b22cb4334887f0aae2ac41c789cb11060fec5bb879d09de2c1411b8a7b07362b244de81bd16522cc487b85851716190445181810eb12dde311862b0192437430f49ad9b6e487a48fc7870b0a228a440c5411f611e7e1a38e328b132cc4458807e8a2746bc00e450390d20fc226cc059165a1f943eb8a97137a2ca2264c9cb05ee08d447e822912d6087c4b087a50f461e643cf88231562088442384a504fa188c31388630d7a1b4c89c80c9016a08ac54f82cd162a044c03784c9009e2c1433d86051d9e2ca426c85070a2615d42bf850300e616244609003271e45fc2eac4b309720d822c4caf3201222c403144d989b2317c2ea85888457016459682f7139608d447e822912d6087c4b087470c1208ac5bb88230f461e7c3138863041602d442382cd153e26b4594806f160a1fcc302885111622304598888115e508ae17b8233123e22f4115820b0f2e40fa5bbc9cb05ee1e9411988bd123e) (ReplayFast.packedGroup 6 0x2cbc02c8b2d002a2c944e58e7308cd08ae31584ef10f5088e0428b2910da2cbc1ac81ff1592272c05688b3006e2b7c44e8b15069610d41118bc70b8e1f3a042c30f16560214a2b88b312fe485c5274085861e2cac3d9886d165e07fc5648b31010a2b7c245822b1c9e10d417a448b861e2cac0ff8ac910da2cbc59887b3010a2b7c76790511036206416e826d04e628ac3e942f5a0de089c5c241ff894e00a4598836310da2cbc242801500b226f424585390a3a1bdc7388ecf03fe1a5417a8644894f0d8c24284a718522cc2253c86d165e2ca400a8b250116016459689cb13da2b7c739906908cf07944e240b181620bf2232c5cb170500de45980372156047a01bc8b3215a00da187c86f10da2cbc403805e85eb0e9c298852f04de09c491c803d28e507fe5648a3f1662528c21a83a723ce2b7c4a48e15165221b459781ff138908ae00a8b2518a22c520ffc059165a005459289cb112a1c243838e7303cb20bc45140f18322005a042c34b089a0d6400a8b25010738b43848063a0a618d2014c02901062ac2014cab115e600a456f846f00b22cb400a8063140e26d458a86f7164a155c67e8d1301c2520453d4029936a2ac4014808380b2018c5038b150dee2cb42328fd517fd018e4da8e5915be0b0c014c015165e2bcc2ab8c12804306cc58e40158f8a129c1ac802900b2020c5648b2d15e61d1c4e585710372005431686090096173c598882f11c23cfc6c7868b00c6140444a889316520c6c45481ff09b226f454b8a450041018e6c788a2804301645968a970fca2c14253857100520d6400a8609009618b457981b903ca2cc4042882f0a0208ac187401580b22cb40418ac9094e15c43a389cb162a0bd430a8a7b002a2ca451e8b0509de1f8c010885d0c4e032c4de846713a22a5a010c059165a020c5648b15002a2ca451e8b05094e15c40148af305ea06e489784c9137a089454b4015962a129c2b8802915e60bd40418ac900b22cb40dc8ab10f3203c43c380630a0e0084582805f225e13241028225152e193c08581091032166400a9029245900863c38059165a1f5c58a861514f6129c2b8802915e60bd41ac81b9139614f42c4888d105e23842c28c850041018e3c38059165a1f5c58a861514f6129c2b8802915e60bd41ac81b9139636040d3861d160a1624446882f11c21614010c68b04ee018c44a802122e9187602c8b2d225e081c264461581062b240788fb08ae32ac402c8083159203c459686510cae19c43368b1514f62c1404e8103147a091c32690fb16510f164138825043d020e5588a3900522bcc30a844300b22cb41ca8747139606e44498291184e187420380830c5a364483e850103fe0c6c866408380522bcc02c8b2d072a2ac42b88615088606e430e8407184e0a4444687471396018c17a821f045231f4498871901060f1230ec491091e220c89588f30a19185659885cf916203c444d45898c0a2cc4458802915e619ec2c485ce8ae30164596802915e6194432b866d162a2c14302886d165e15c459885891162173e3f78d4b15bd15c602c8b2d0cda2c1432b8b1500522bcc3388a7b072a1d1c22182911d9e2ca464288b5219e06d424a8a49199a0cb454b8247077a3af22a6c51108e309dc87c863e861719e464c41e58c0a22c42b840f180522bcc37b81e506162cc425380f1165211c45938b15105e363c155850180b22cb458a89cb0a76195c0dc8a6888e301645968b15123a3f42078c47100522bcc1858b3103ca140458a80f10dee173c7608d8f18ce2b7c155854d04fa4e0c30a8b270ff614fa30ac6f7094e00a4579830b166207946338b151b1e0aac13b89cb105a23822e7c61d15e515360438933156211c454b84a706b200a45798059165a0c2c59889cb0752023453d886f164e20bc199900d114511c6558830b16621bdc0148af3094e079458a8b0505222b2444882ab1b1e03c423887b324762a5c2e78a7b075617242e385e704be15322e7c059165a1fa41858b310dee00a457984a703ca2c5433087b311220aac6c78747008a3d8431f825f0a0e15364c9810d1362210a238cb0500b22cb43308f9f13962ca44678d950fba1444633885d0c2a03843e0824703d20e2c1d48a9686171534597805900522cb4579830b15920e5439780f1086e048c56f4437886e11c2185c8b10615153607890a48a7f214c3b3885488e30d2c2008d7b1cce0f7c123938483cb0794558432390d20fe20f2c5410e522cc401489b5165e1bdc44a8e5320a21fc2078c53f0646153444c80f111ba2c12078c059165a14fc2a688990e522c543548b2708e22b7c23a8ac9069600a45798395064610d437b89cb0a7a1f8c3308d7b176a3e7c42980f1152e1fd459488cf1f4a14443e782550ec2173c7b440f180522bcc02c8b2d072a2b7c52580ef01e22ed46bd8747139609241668ab1121e21b4597840114ae079424846a980522bcc23a8ac908e22b7c194832323522ca45028a970d471ff4429454d8dee14fc0148af31662153430ec291159115360148af308d63b0456f453f886a1bdc3978895166114de1ac84a7936a2cba24cc3b10b910f46a54881a878723046fb895486df0d1c40942819d464244071818e805300a4558424d8fbe46e43c785851ac6441c6e281b700b9089e40c807d85b60b5403e80110b1e2f441e1417f88b6))) (q (q (ReplayFast.packedGroup 6 0x2c7c30888e716ae39b434f42758b32178c0e1c3cb0c9d03c645881ba81530edc078810f0012048c13a85570152396437b898f020613dc97640a988de0024258848b01520eac1ab81c3127509d61db810f10e108461db8b570012005437b811f16be39e459040f188de0e34078847d04e24ae40a881230afa3962078c46f071a0024108821d01e10846281846f071a084413a4503876e043c2378387071a0c941f8835710e113de4f6805f15fe2a1c6898b3a89634ae430a8502842311bc1c3838d04c20a8c15381231cb247cc08f82110e7d0c8e056855281e303c41fc81c71cb108462f08854821f0edc191900708de043c1c68325043637341c382110012223409184b122720a9c1da87b10a72138c0e18b650c450c8e1918210896309d408687eb1cb2179c8f991cc8647048c1fd80090db1070e08f8e58821f11bc004810f06460fc2087c3b7021e11bc004861501320c9418f8e5921e202a40e183f30962048c4c7810910de190c0818e1d079a168c3fe84e109ee50920e1c3b7001211bc08786151cb20264108801527fa070c03985a30246263c321810309c244e429c84e31f41185695c82e100e2070a087c46f0012185416b810e8c2b4ab4078410f8246043a2e7c6510c89043e0878e588b130edc5ae410f876e0024237848b0152038437b81cb023e043c1d58abb001200545af8e79155d15f637b8573801200542ab8fdc81e30fc407883f88ae31ec443789968ac726045884227844e206a2a7c25f132514ee0e681c90d7646c4063453787422a2228ec2db08d64d02286c3b716ae2a1c57f8009002a143459d8fbd093d14361b188b10a190666026880300121814344872f0f061dec2bb81990b861bca286c1bb15a9140633886230c4a033c43244f3a02a047a26cc00900290dd68318495184e048448940e78696039c1ba421b84364c32264caf10d1a29d2253c6bf15e90fd62d4928707e912362de881c8867067c219448b843a0c8c6e64467920e087a206c6750a9d0dfe7f689cc86173f3c5ac42f1904e08a2124c5830afa23220d2c2291ac9050e893822c802b0054558408584b208340038cc480b309f43ef83cd243a337a010c1031d72193c297925f1d520e3423e814306fe05a477f4015810a2bcc00a8b25034a29ec0f08059165a0e8433b802113960f4c124844510da2cbc6228f3704ee0c2c6c98f7b043d092600a8b25010a2bcc01083d3034a29ec12488951126309c20682f1165d10360428af3002a2c940f08059165a0e8433b8021139641cc203849506220c2e78f865e85e302145798015164a078402c8b2d074219dc43f849509220c4445482f1125e25144b4840d00c206140c487590be20c2c199443f86e623dc20580d1030a430a205c0b514390dce47f82771f360c6c1bb430d90c20c321acc6690c4a3c8c186c60f0655069600a886f164e21b45978557034a220a124cab1049228e217ac43d0a1a1234484822905ce3d3a127cc27069602e4001832a849302145798021087a00545928359080241cc44a4021956200844e241a98d0a0104081873b1fe90086558886d00b22cb400a8b25010a2bcc0108a7b03c20e843348ab11662272c597855703723cdc60988831a222b7c37b81a900ca39644b78ac910f6093c27787e3181a187c311402195620164596801500421f8c3eb87e50f422c145948a97057a2c54124935480432ac40d48059165a005459286690042217442f9045049321b42ab41a9905a28e2010cb3108160054592808515e614dc010853b061a1834304860f10c2044c55889cb0352124489581d911c608b41f0890315be03d41b98ac908de1a120d4c11300b22cb40428af3139610d43428ac90352119c116890305d603d41ba82550492081c5948a97225e0bd2186c059165a00545928669010a2bcc0dc81df1f2e2cbc24886f7086a43aa010c53700b22cb400a8b25010a2bcc334840b02262ac459889cb1d0e218c0108ac921c60d34186843f08ce00a40ef8f970daa4f1c3ac84eb05fa13ca233c82f14710c363348e87092244ac0ef8029845a219447d8a9e804300545928059165a19a4743808515e6272c01483ab1652008458a809d0d0a091c21a804125521244247912b0b8e07640ef8311118900860148b29002a2c9402c8b2d0cd23a1c0428af313962f6c010830d086a0e1c070906b19f90c36247912b20ba087c13b830d06224aa2010c1d900421242205cab1147206960898059165a00545928669010a2bcc4e59139080e1024416822d11f6069431189c30c550696558811300b22cb400a8b25010a2bcc2058a97077a101c4e58409105a01944b7822d11f6087c43f866909c613bc2758b0510f6013440181d108ce081400180d10ac61a0c0d285210ae5119e41684a5208a1c14312440b810a2bcc20389cb081220b4032896f045a236c02c8b2d06b2005459286690fca0a6411284c885333bc443d8049091a0a620b9c47d02e50c3e1a387f51c1d0bd615e8b04845722ac44d4085810a2ac2055c8b90155088e18c805c83ff114c625418185f225144b48983081601840c28181045620c2042c223166221b40ff8ac9002a2c946f680851652022c2338adf05ea0c3c595848515be2cbc00a89cb10de2c9c2ab882d110615bc40c81750b1e0f4217ac411061e2cac0bf8dbf05e9119e0428b2910da) (ReplayFast.packedGroup 6 0x2d745f78557100e11bc1ce8b3516361be44f9439da3ba155c441840708122fbc6098b65105a1e1c10f8863120e34e4199c69f0d4a06c48bd42a583422c8213ac33315790806a2886768343002400a86111f7a14347108a8682eb161c35240d783be1d4a060c6111e5a1a82050c5150bc2451202ac2a50536154c050805516e2149a050cbaf1a12004445290b50dee05442b940558aa612ec24282a500aa05d4a61800905361bbc39d88a5175e393c40d8819044e0fa42c7827500ee080406b81a080ab0a9406080a102ea09f40d6829b0aa612ec0448abd076e1214a5f8aa7156e002400a80550e090cce3618ab280ab002400a888d100e2ad4204840713662d8441687d700aa08b44c88333069a00cc423849286671f5c43189750a360ae612a8dc71b02176442242a58112154c14d84bb035a05d405082a504fa1214004801505720d5c3eb8bef07a20e744178ae125b62b2c02a840106960e54499848f12ea0cca1e8c55301120a6c25d8485035a05d405082a50012005415c83570f0e2bac86d8ad481a744ac069439d8aa6022414d84bb090a06b40508009002a0ae41ab87d717de1b0c5f1882f105a304c204822912d608ec3058cf51142078443d4357966a2d3436194da85732d145718e3718250a962428009002a155c354820485470edc29c83bf1a8d08164f18aeb16762d145a687870c1619a467a862310c62c4427584f106a60d441df82cd1e9a25a443d41c18f0e2f0a050c3b701422aea060c1751cb2147408f40a1876e00242a9829b16ae39b425d93f9076e05d425d84850536154c0048e4f175e530c0e086f7114a39646848205161e14942fd82b90142193c37785e9040203049fe858f00ee44440d04205876e00242a9829b16ae39b40448b43167235cc00a41c1876e0a6c044855309762d5c0048e6d00fe07044528d0916860054441882f081220b41db89df0b8e2ce43058667161e06942928b9f0ea1028629280a0838332dc30f417582ea414425d829b0aa60a8c0e08b3b18262b820e0c3b70382002400a80890aa60a6c25d81ad02ea229437b820505460a94342832327f22d5a191cd13150e304c53942a5957a304c55442a38aa60a6c0048556840b0edc184848520ee081473686c316d22b8421b8aca840b0a8c609820513762b845718ae5151e2b0441782511b024aa42ec862e85470edc574840f15410816609939713762b845718ae5151e2b04441882f105a14f412884090452360495485d90de107068148175876e06b4044811f114a05d40e08011039208146d38804840b05d425d8485001220648cc80750b72387a0e0c3b7035a12ec24280890a4a178c2ef8805103a215417d893c82eb047c45281750382342425d848510322d8c10241c1823e229425d8485054622940d6829b0aa612ec04480090082171c3278557038108162ee893c838310d4070810306ae173c0e0832309690706242861b008647742428bef18260ff41ff8b3b15463d343d6840d034a1d620bac3b7023e229421a889b035a0a6c2a984bb090a02240048015109220140e082051c9e206c40c82d3054a01042c7855700ee05d46d381030a72010c1ab8c130646278c5a28a8707fa182c3118625019621921abc3b715422a141ce8678864712145368c131e9a1242152c11f114a0a8e049847883830edc402811f114a10d424280091b4e191404980e10d06080400885570dde17a42cc810927fa030423c82a303822d345518a4915a907062c781c085470edc2c78b570383220c1fd83d0835b122c7279051035a2ebc08f92390cea39644b187d2835b20642bc829b0aa60d5c245881903823f343e990511c9e002c3fa82731cb2091c3ea83cf0af20a6c2a984bb0112002400a8b5f0a06278c59d8b4516423ef45888aa30c220e7c34f86a71ede084475786c5035a3cb4233815883830edc24590511c9e206425d84850536154c004897d190e1fcc7258a5b0a46342426e919913d222940f58e1d0b720c8c6e981c1054a0a8c28c869101aa373a281c5530916393c113905110320a6c004800b0fea3f343e9827318a60fec360400b80161f22245c8190af2206c14d85530976121400480150ac62ef4192821d00ea46643e487f504e61b642ab848b0a063ef238cc009002a4d74382cbe315651b6608f90411149158e14d855309760224643856300121aa62ab8c130085158e00480150ac62d1233cc3b716722d5c5748f55150919de59d928d164119d682886439942004230fc11f1132375a25dc3b7053612ec57e80370aa6185669c83568537229c2a98bad0536265225dc61f0c86022457b8615001200541e78aff097626fc416882f0cd2220c326c73d030a4322321c0ad0c29187e30a8553015a2bd230ac42d0c2918765a68ad5247a2d12216c0371166154c216897f242e1cfa30ac0890aa6002457a8af715fe2b6425d8f7d0bde19a431190b70c4a012c82284eb08061c122f0c1a71089154e458889d1162154a2d1c803009a1a24809457d84ee20bc0a9821e86fb0edc9018ad306fa2bf2258d14f18c22ad2044c089116212c42a9d029202112c604488b111390f460d083d0811312c40444503830e1d7c6098e8289ef188c01388a0896320642bc86f710d6122e00480150aae182c34f4275975e393c16d8011023e09d2237ca4d25290d5e1db8009002a)) (q (ReplayFast.packedGroup 6 0x1c43e41318f3204c2094c3bd025119de33b846e8ec324040d0403b916200ea3a6c87f25c91d1641687448e771a5c4c0472f880627aa32ec65d08dd0f563f983d48e530ec46bf44a38ce2128a0cfc19f17551c7631d8cd2881b103461642a385461622363c60b0d8d1a1e3f48a4482bf16d40af40e587561a1a03dc77900f5000600080e4811b0eac046425b9006096a0dec7630379109e45d84268e1f009c4324025804a211a230c46122f91c164538a508933252424c428b8fe60a2a224c7f708911bc61d3947285770ea415d46ef84f63052360c7ed1e4d08e63ff82388d770ee43d742438fda090a19dc67f06751ace40194c48d6333c423746a98cf6461203ec2dd00f91a5647a820081ef03dc2454693914e39ba01fc055007d0fae1f584b4847708ec7904691910a11ba347cfd907391a0e8498f208cf351bc7904675a72e3c82331d1ff0925019e033846e8c77395418545e39c7206822b2c9fd185912ee25d80a887171ac400a41998d660052004ce770c3e0e3c55583a114de0e2c557808f0aca178c0048aad009a06643fb8c07266a2e32004c38b155e1594004438b9cee187c55583a114de1f9c8e44009956619cc30f838f0c5a023c1c58ab70c5a39dc30f838f001225c431d40099cee187c1c788cd00122afc6998894871718b46ca80e1071646dc21a88cd18a2378a2b2cab30c5a023c73b861f048e09a455b8663155a1f7428885648cc739dc30f826915560e840cc8a6e8bc7187c1d08a6f01fe0e3c934838b0c3e11b448c45598d76005228cc7dd0a223d5c79d883f10820a3a142c2610715066673b88030332467c1c7861f1cee066455b85e30cc62afc026880315660efc28c8de9155e0a144358ab5221a2ae42b08f8f0ab2005428386bd226e3c0a331c803298a013474b83bf050a2eb22f1ce77009a200c344868315662abc2f18abf0012276400a45e38d061a2404785e31b8a2ae22f1c683155e1a24559808f0ca2187c73b8803298a0e3c2f1886b156a158400a8cfb01c2382c00885e788da0e1a2f1c88d0d061a24047891883332aac55e818d00aa2afc0cc86890d06147c5594199831a015455f8aab0c3e066455485e3123210f400a86f7183a004c5578fb1156506660c68055157e2aac55e8e770c3e066455983bf0a3f34545574199831a015455f861f1cee200ca62804d071e13ec50c86051c122abc7a994310a3e179c0cc8435183a4c9400a45e3831a002430f8e7710065314026838f12321bdc75c808f1432382c7a941998c3e0e3c72794650e9a052a0c6caab074229bc73b861f031a066427dcfb10a820994331418d831a00545598ab9157a2adc30f84fb1d8e2afa27dc0a90e3106660c688cd155e005455b8ab90f1e2aac1d08a6f1cee09f430f836309f63b8c41c883701522aa40cc8aad0cc21f74288886306a21f04659870f131513ee5578aab156e39dc30f8015074229bc6b38abf157229845568199900653144588198831b2ae45558abd074229bc55b8e770c3e002455f8ee30cea2abc33c818d14c22ab20c6cfc7009a38243028689202615dc39085e32862481c359877d031a01dc27d805e8cf32abc8868ab28ceb040c74a83bf155a1f746368c8a8ccf193c2ef8c950a69198e08183b5071118e6106892a876f0e141d383af016d01661db80588c3f0edca5f4615876e23922f0c3b711d917761db88e68bb30edc4bb4111876e0442083c3b7020d02061db80808b9f0edc7c34129876e04a22dcc3b717b9163e1db89e4807f0edc01f4579876e198a2b9c3b7171d158e1db8a468a730edc29c43dd876e0f722abc3b72959103e1db840e8aa70edc71d453b876e50da293c3b726c514761db927a8a330edc513450d876e1a3a1e6c3b70799140e1db8aa089bb0edc59c44b5876e2bf2249c3b716a1122e1db8ad288f30edc438446f876e2d5a233c3b7161d10de1db8b1e88670edc34943d1876e1a521cec3b715750a6e1db8a8484030edc5a541a1876e2d0a0c5c3b71009035e600846117fe02da044c3b7090a2ce45ab86d317ba0edc04480d700aa14e4185848503160edc59c80150dfa32bc44a8ad3086a1a1455d418b876e2aec72781a1217205bc06a863881af0edc59c8b570112062c06b41ad821630f20d0c2011c9e2ea40d693d1175206b47ef8433034108065188e4f1fbe06b435d8595291a44440d041ad9a4e05ba0d0cc1119462fdc29d801083170edc59c805506161bf400a86f716ae1b4c60988671e41035e1db86d300aa0c2c2428c131e420a4444a8ad3086a3b940c580d70b4e42dc1fd8abb23a61a14437882d2369035e1db80d713be087c203888281130edc59c8b5711ce02220c5c3d3055609da044c6d300aa0c2c6098f21112a10d47278883044e30ca02ac8070112154c14d84bb035a01540c5839d111a2d940048557090a005420683d116762c845a682010342200c026871c881b009c9aa89c687a30edc5ae83d116662c5c59a87d70f0e220c9aa88630802102420384eb09e2087c5ed890712c2161c19943d187a23a4437d8cf51106188c204840709e222841f4c1a51a890f466898456873b0edc5ae80090aae005459c8b5711ce0edc4ef89f2831718541db8b5d0012005444691dd17de0e7459d8b4516423ef45a68573154617dc0c58bd313b63e5c796839f0a2a0eb21cec3b723ba) (q (ReplayFast.packedGroup 6 0x137e26f8f8c83231c7c1c586b5032221d461f864f09be29ac29885a08ea7054435a47199dd21ad2182c5590d6a16f418243f980224f6c85483f88e0b218c40488908db3177444a46ab808a21ea28dc6e90a350fe60b783f88d2717c43a846778dfa0cda339c1bb23ad190e22c83f123ce398c25f8dcd27ad17ae449883d0a29146e37380768a2b0f4c284cc27055113ce3288eb90b11086e04a821b00f5135e41d8707112112a645c886d082e0ff483883f30dd21b9c4d0816d0d5601dc72093dd068a00440b784bf098614ac0fe81390c9d127e45c8dae890f0aa449b87891776331400384d3191630c43ed898a88eb0084081939d059909c686a846b04e20f341c243fd917252521d9c4ab10c50c8e1e8864485cf48ec62487f504d235b408593db24ae0422166c7310bda004213ac8b916cd092636a8c68840b0e2c9c5801483b3077c0ec88c482ab0f7c1f3873902a9074e1fd83e282ab055415441bb8f32055e03c8d5481f3017c07c805f02ae21b45a2415780be35ac26c886d16761afc26c805f16761be40548aeb16a6209c41289e30c224d542758156835714547c7415790c63f741a8815682b3032c387404180fe047c02a805f0876355421d803715fe015405484d902b201043428c2516761afc835832282b3136421d860b006e2bfc5a68b450fae01540548aeb13c62d4c6b585c7189e22c459d86690d7e218c10286230bde0d4c55191b902b1047e03f886d00aa01fc08f889d008206ec43784d900be2d14507873b1621047e02a80a900fe136408f8041035621bc02f8b45116225f45a98aeb13c652bc59d8b211622209c41286771f22184437c850906a60d441668f85043d06ae23a80410a621b643e9411f876601fc02a80a909b222cc45888a50dee21bc6aa805f168a2d4c5758b2113c652bc59d8827104a184408f8b5f10c63e142f7811306a600a208fcb3b15fe1bdc24f8a8680ff043c55988b100fe047c3f584d6823f043c559812300aa391c02f8abd25021a4c08f403b80fe043c559812300aa1f3c01d8abd00be22c4a109010823f2c348aa410f80fe043c55687f3023d06367238862823f01fc0878aad073a136462687c91ebe2aba087c0550f9e1d1c03f810f0dee37a45d68abd0e32017c5d7910b0fd6190a087c18d09b20e7433987cf155626cc3a887530bd6078408784571579043e03f84d900aa043c5d688a70e0a22747238d711f22047c557418d8d7e13620acc66909d617dc469410f90c21f3c1ce8aab00fe26cc26c805515720abc33486bf016a17dc0878bad0dee344c34f86a11f2e1d4406885830bd623dc3828907059a2ad42f78158821f136435f87cf15561d1c02a8ab910be2af46098719105220ac05487f7154d01fe02a810f156a3ea426c860b031a2adc0878ab504922ae40d5883710720aa413b896909b226cc4128827101608a403f8aa902a6074a03fc9b30452229c3e78aab073a01fc0918ab316be11a40ef887a83570e7455b810f156a1f5c55c84d917aa1f3c55588a7049226cc9548c5f041e209441381ab155201fc0918aaf15662d7c0478f972296145c0d241ab873a2adc0878ab50fae26cc26c83cf06a6453c5d6869308761bdc5598aaf1f0a4514464418d873a063426c87cf1556229c0d5807f02462acc5af85f6831b0e743e780090c3e1a4c0c64249821e2ad43e7839d1f5209240878ab505ce3ea413a839d156e2ae43eb84411552136455b87cf155626cc1fe8aaf08762a9c8a78d7b17aa1e44510443b914e13cc5d643fd956e043c5b084d913723e445598693229d0b9e0878ab505ce1de455e42e7873a136444688a7024601fc5598b650d7e445a13ac10f156a1f3c1ce8fa90356092630f8693001106ae3e78aab155213640aa8ab9136606ac30587cf15562aa41ff83fd021e2ad47d484d915722adc4d98bd50bde0d4c12481d389521a9a0d5c43b02aa0f8c1f0848f09220b9c162886106a6074c0d582490d4d043e087886b04e911063c7883717c109d63e78abd26ba0a1c26c410f956e015455c87cf15560e744d984d9079e21ac55e818d021e2a9c414882b02462acc13a87ef11061024475827f0452241c40288610a3625d412a83710882121c15486fb0ea520165bd8bd5069e092419947f78d92182c1ce8ab30fde0abc8718b7b0c4606e401140ef81de0bf23e7c0370f9d1fbe559866907391f3e3a78aa7155e1c6c559839d16be136487480ef0d1a184404789b300aa2ae43e78b7b157a02ac554914f0d7e33bc7c28eb7064d1f3e559839d13662abc04787ce8fdb204414f86148f9f18444148a5c8f8b294c8d447af84de1f2a3bcc05500bd1dde35480108653027419486848edf1c5c3b78d9480071f040d3898b00061e523b3c7db0ecd04c640381308667218419947698fd60cc2379c70312b900ee349803a8d73182c4fd42279c9e089a34bc6970de5005e34b80168b3f1a5c2cf40158d72005235ac6b500291cd69d9801482df05bc00a416582ca00522cbc59700291ba6374801482c3058400a46ab8d5600520b3c167002905b60b680148b23164400a46e78dce0052398c73500291c9639280148e431c8400a471f8e3e0052372c6e500291b8e37180148dc31b8400a459b8b3600522f6c731002916362c680148b3b167400a45958b2a0052011c0230bd9108e36484228ecf) (ReplayFast.packedGroup 6 0x182c431834b15ce2b6c57189bb0cf220f42778db3225e0aa49e382ef045105c645b886d0dc61c7c36286b50856137c0b8864480f721b455f886d00f61c665558aa708862792335d197156907ee45b86e30e3e1b1435a948f14d626d40b8c64f0cfe299a03dc86d10d6016c0b8807a831b1fcc3354171954e2aac221889302423b3c305818d0c1600ec42f8ab5157226cc55685cb0cda13bc8978db3278e0bbc10f407b916e1b8c38f89df0d6a05c40b3816f00f6180c3bd87810cfe07ea02dc86d00b62afc436914f142e225437b8903116e1b8c44587190085016e436805b157d0e1645b86e31222252a02dc86d1f32016a06ecac501ba2b1a02dc05b10da225437b8b6312020e12495d14f00761c8c613894515e224ac5614945a29e00ec4a289fb8a9e414c55349f3916e41445b186ed111647b4301898513d71fd450d405b90d64a6443689eb12021b8c02d8605116e27b437b90e693db1dec3c094930d6927ae8d0805a93bf1b8c40e405b90da2afc43689df1556439c02d89e59dc6224a02dcd6b287e50cc221888f2846492402d8ac693bf21b455f886d0076277c6cb86f712021b8c021838b1f9a346c55349df90da3e64436803b1556240445b86e313b7222c1fd91ed091e180c92149cb8e1a38b24e3c39515ad271638f8fb093830fc427d8e76844706dc11149b58e3e19124d8c71f0c91268637b87ec93331bdc3f6801084b3083c12c49978e4200424cac4eb11a514a62948215218a1502426c21f0e821c3442648b19162157a2abc46b0aae14c45bb4991872a35ea058c66d0c123e7c67d8efd0bde02c24c4c609014926066bc801092ff1c94008497782ca1ad24bac01102da1ad24b8c39f07420e5454d8a7f09f62b324b6c7471169258e30584f11f65257691d8c490392028a4a2c95d072a25124aecd8f158d251649e87c3213524f638b8fc492774f1c36f43858dc60e142ca859d23da01dc19e816712a524c64488bcb0bae354a495cb6d1bde153a421c85f069a16dc463454f8a9e210a48cc6cb18d11b1638f83848483077c362824081e7379c824850701c203cc340838702260f320bec00509a605f2489cf37043d23ee47d8af4922316541138014921f2ab45578ab7120f18443868d2292072abc386891887e32aac1d08a6e85a311b40e7407b80ee47b4168807b07e21c7c01a85a1071524067cc8a6491ff0d4c17e48fb967a10f457040258416009247ad33b091e124447a925d151123d644a8893184e433c18886b703c2077c17a8a728b030d4c1ec8bbb0b06160446944c99586132457a48f39ace224437e8b1691db1f5c5a3407b85a24eac03d801691d7206440d8599059e0042473cb3d15ea3bd44cd8aca91cb1be437e8b229143165c45048e39806307458b48df94ee0e8457748dd873e2a6454a8e9d151d22a6580839f1549049613081249133223450b88950bba061c1ca8bb6903f09bc09246ff8dfe0aa2350c86107b61a82408c89510760c7408c805c8fdb166c1c5446f88de0abc59d42b78dc220e490783450eea131a15ac2b5056e200c02847d18b2a207a3dfc26d10311d4e02a8672831f063c13c9163120603d22c5c59d103107ae3e481eb1d4221521a0c1f90682226414f449d917212749a784831116162c6b8403b80760e722facdc70f7e1ef412b85f48abf19fc828855e8c3f19fc2af46158cfe15043e894dc86cb166c89188a88473414472788190b3616742ca817f002247c44f440cd91ba206201dc03b0c3e204430a875307f60d1c3fa80cd04ba1f9c6a640cd9c2e215201dcab70ea60fec40886150c3e0e3c1a3803b0faa1f743eb8aad156a013411c80cd11be21540f9860100ed00ee30a8aa700762afc55b87ed15723b8c60b836511251fb630a8aa700762afc3a983fb071e204430f83471c662acc0898485100e238c3f787ed157a022c6f681ff1063097c4c482770da60be40c088311ce60d7478f48e3900e1854553803b157e1d4c1fd838f1022187c1a38e33156626cc24286690fda2af441686d321ee022c6f6882f04ee087c202818091c320645b188dd8b2a01da2afc5410abd236e20b88cf91761b8c44548cd9e7e364415447538c2a204430f838f068e1d4c7198ab30fda42dc55e47ed8fce3fba3a9c615154e00ec55f861f0fda2acc4668abd17e6105c554844d112a1bdc37e86e70ea6366a466c7ed216e2aca465d46d0ea11fb630f87e70fd92046408839c91631c9c4cc47ff8a8a1f222fcc04d0ffe17e43448e031cd23792455c00b103122a641c88a78b362286390838a8fa319fc5d24341917653841a087d0913b1bf436181d6913716541c5489991822fcc20b86eb0c064d3c6b88da1078522162cd881890ff059c00a487d82fe0fca438c2eb12d921a674c9048870b1b8c1c5400da83e003219ec16f0d690c86302885710a20c0c4018348827322dc3028857116e18146b8833d0642181445b886d071a0e141e681391be5219e04c85fd10ae214418187f506910c0604c80970fd647bc0868d9f10aa14b41a48301193e1ec2432ce7d0e91217603a80710d2d213615584729093119c2b18cf4908f1fac48d48398dc21b9403b400d801a00421b7c8c106dd20760b687250d69204e2fe87210f010bee17d83391a39202603c846e900b200400847f78c0a3492232c46511d51f3e907860322d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54435f866900ae1a4a083c139020e054c57d8dc515f1054e0838139285e016c09c810702a609c43fc42c587a6218c32080bb0eae07843ca42718cd23e5c6e2889107a6275c1624153966e371459a4115855619a430481191aba3e3c4318e87055201741a9835101621e542258641022a1d5a083c3ed13ba04e40a982711d820c8c09c805b112a10d4436810724c60b32191c1390ff232043348f9711220f4c162c5cb078909c644a886d1f31054e09c889100b604e49888b33166e1e2441d883d02a6225421a88fb087a21b4083847504e20b320a9c05b16be2de458b836310c6363c44a8cfb1f1e10d407080bb0a0e0e1c3ca8681022621b41e6413980b60b1437e87110e1a1c4c57a8b3716662c5c3058153166a3bd43eb88e713362f5460b9107190a091c107843513160e34436813885eb14e47828d46858b0544383870902a635ac17a89bf15f62bdc57c88350fae1ef460b933706321344190805d090e0f6416283b2864315b41b442f590da2ad40a8815310da1c1c38487191dc62ae469a836311261114043892d156e4aa4a44848683b3021c0ec893301a5058e04e8103048e31bc327415387da27740b186f700b6054c4368d3507ae041e5548021020e09c408580111d9e14c4191415382a2016c43680091572223c3848707107a172c2f586691366054a179cea3049e0384089810682c7016c436808e82a725a4412882708d2087c0a981d90be2058c24842a78dce226a0e9cb63019a1ba420f81670d6a328c16641c19fba29544e6415383b211a43ac415180b62daa03dc66915e9016e03c886d157e21b4555805b00f6054c33681d303820544338886d116e2adc64287471552240c556843d138218149218374838301ec0e08b630dd907068288651116e07020e9c07b10da016c45b89bd06f61fcc556415390da2aac02d807b03a60a9c435886d100e05440908ab7190a3fb450f82a9008610f448189c112522f3c3058ab516c2258c89588630e72459c10f815307c5054645b8043087a3b0437b8f6702a10a9e4368aab070a182c1e7886b10da201c09084891fda32141548937054e270455a8b61155e258c43182c1a092307405d835a854f0e14436886b0912414445b870b086a4814376888b23da180c50d8c8502423fb413c89230c1609f421a8363156a2d8443182592552223c7278321130a164c6478109054d074e02d807b10da22dc3d989f3137a206c1bd82c10fe6010c555807b10da201c02d88b7087a3b0469a8c270dee0544090854f06220c6c4818a8b155a3ec43438a6e82a31b8c35a888b02a2074a0e0c88b23da180c3bd85410642027a0c8c4ed09ca219410f4171836a11c203dc07b253104e6081805880f721ac1f681c110da2aac03d805b032205c43d5867b027105c602d886d032205c403d82f30ca219b417a8139808e1aa4008846b02721bb4444937c85eb158c7358c411f610bce55c8d6b05e62adc77187bd1b8a141c6de42f397de182c6b588631ad62ad455b8ee3155a1ef46b08c851b8a441c77e850b09a2083c05a82fc85d7195c147cb190fae2c6a0c8c17100f621b45578ee31acd05c602d88b70dc605c438f86b51f6252443c08603051e0644445428f8dc622dc4a5417190da2aac0b881c180f60702146c7d71915070643680431dc634d20b8c6e310da01ec02d88b7111647b40e08171031626120e0c6e3116e222c8f6860313be27b43908139002105c63018d6b02e22adc5578ee30cd64e9a0b8c80310a103ce5578ab71dc64e9a03dc05b00f603cc0b8886d155628f43a389bd155234d455c883d038109ae305812112c609162f78c2711261e2441e85cb10c609e4154835305d61ce4275848f278e0bcc10f417180b621b455580f300f6299421e8aa8825f1144227860b1d360d441ed86a710161602079c07b116e21b4371842b01e61c7c3628fb10d6a137ca48864f1026042c45640f390da2aac43688b700f61b8c4de8e77008610f455a8ab9155e26cc32b8825112a222c38b83fb20ba124417a848e80f721b4555807b10da22dc0b8843501e604bc12283cd04e200349c185fd10ad091614685c0838304fc3058ab51572391c5458aad104a11cc43184ef0cda3bf447b8969278e02d403780d081e721b403d8171088a111c21a8363155e391c32b903f0e1a33f405d8f3f051e03ca0b8c60b0e8e299451e81211126225437b89bd1f62498409f8ab515722ab45458a6f210e172c277896900dd05564de8e76825f1fd41348dd1123501ee43688b70dc6277c4de888b083a47b443382450c06261413588ad025e1f1c989851d0b22171202dc07910da21ac55f886d1556016c0b881fb00f621b401d8807102a285c8a78155159a0704567415582aa1c8c96083710f761ee43da860b06d920564368aa710da00ec221870b916e2d8c37689da82e301ec436880713e6206c50b82c1157e010c8a787b300760f9c3918d97184e06c44fd41558242018a03dc05b00f605540fd817115ae2d545768b4f05df182c51d417190d6055403d8a1702e22b448838ace82e3055402d81fb00f635ac391860b173651aa0aac07b142e016c0b8815515ae2d54576860b0e6e3b320aac86b02e221b48a78155159a1c2c56841559d9e2aac1ca87b30e46309c09082ef10be4b048298bcd0c6a1e2440a8ae3161236cc0aa42ef872a) (ReplayFast.packedGroup 6 0x21b4371914f08660d543fa90d501da004439283c286830d0400943559ad640fa0f9c70d0d7e30745c582ab0272298c48488cc81bb037400988b9032e07cc5b38b1a83e701e443680dd156e1fd45b581758e06372c7e840f389222b3206ec0cd0f6635ac0cb888d10da03743ea880301e5037624f8012819b21b40f98ab70562004c43681f300f2065c0ba8d8b0f562fbc06680dd06aa0f5c1fe85fd10f10d56305803b229e010c4318a330e5a095c3868858819b004c37188cf110e10a4066417590da201c03c819716be109c0cb886d07b205d4158886d09610ac603c89bd032e004c1588d8b06aa21b44874355802622e41a383af0a86362c0cb86e308c200442fe87210a750ac603c835510da0f048bb82b0878321b44de8ab68563065c43682b1155e1ecc3d58d6b19ca4f8a1aac55500260d1c45c88571bc2463440c42a789ba17747fd4203a8163c820cbc86d10d614740cb8abe83f7182c101419783f6004c0cb81f3054e0d541a38581020630041e082cd0c9e38ac00885df1a41160600983550782224c21a84a926d6010a1e0cdc115650a9e0cb81fb03e6147415882a707822cf45a3849d80ae2c4a1e0c1f303f6065c15382b100f2201c2c042a78562004c1e0851d068e22e40ba8593059a0a9c5f98987098e3fbc28d81ed093a23ac08186671a4116066a3842781062aca0cbc1970563004c45c8de0832f147455f81fb07a207cc2c084270ce616ec00988b9075e0ac40cb82cd0c921914535838b0ab21ba443a45bb83e61eac6b581fb17de2acc5568aa7156e4cc48718ded0be9109e2c081fb084e19ca2c0c1fb07a207cc2c08593059a46022c9c01310324634740458180f207ec213cab30ac22ad20fdc1fb002607e41e0867f084e28a20fdc51d03f62afa28ec037002507ee0fd81f30a3a16022c8c013082e190a2c0c013075e362c33987ab1ad62ad40098d8b068e2ae45568ab7178a337c1108247056907ee0f980131b1614746b5856303f6004c3058863156a453c1fe86bd0c4613bc556451d8026362c0f983470aaa14740fd455580260d1c45c83af08c2150c00885fd1a41150e0f88463098914760098b610a3a348440c86030bfa167c53589551e7a1db4325451d812e0f5c8a78bc28a2b2ccc56689ff15c5142e0bf84c28787004c0f886e3078509d61d7854300a2329a0f9c2750025053e1dd81f301b2053a276c9490019137e4a485c8894f004c22c90708563004c1d7841708b226a46db907111f20ac462c82e0831f0d2c3c3918710c6438c306818e89234b0c71641758026105c0ba44898c161afc846444b8d7a1ad2052c6091bda0292215cf3100b90dfe5658a7d101e2c5a191c59d0ab105d61bf929706460b340ba88e086471fb44ba42f38c5a38b45c1844d0dee0bca0bac013082e01c40b3887f0646166c0ba44258c8a29ac1c5441fa77e2a2a20ec657155d0f5e00988bb02fe0f5a1ffca671e810f5e90286ed07ad0fb646d801287c7118400843db92720d4c84382fd09d624ec9aa43d98c122aba1ebd495002509c62dd859e8027004c436807e82f31bec37f41759bf21cfa083c60b0c4613ac3128bcf12c6218c1a58033121625940bc817480b709240ac401390da0e74436805b002619a4559401390da004c55f40838d7e0f12009c10700b6020c43688071566004c25383c48027201c0098270878b1bf43058b8b0ad200c4311869f05563fb4266892084e31afc37e860b171609c207ac90501e909c6138856886db0db41ca807a87674d0c2b09310810721ac041437b903643544ea41519d820c2a041c07907da4a64083808302a20da421e804282a3041c041836900b605441bd886d00122aa4834918703be309c55a8385a25609dc47b86690aca109410f90870f5a270a1bdc1070106016c4368ab706d2010c4de855486d3089c1b486e712210da66bc91ed07e60fdc23682d5002201dc2cd86e910fd0c8e15386b50dd201da041c05b0106351c2c4884f0c5a3b3c1b6807b072a110c1b4823b069619a459a81ff06450da602d808306da213c221836886db19a45654369820e016c0418385109d020e041929883bf077c1ff849086b71e1c252873313062692041c107100e016c436837b0766285c555800906b6453c4d9872307a6309c041836906da218c553856d06e10ece083886d1f320e1644a86f70b16393c19e837f8dd223821bdc05b10da002408388070f660dec50b87231b2e24ac1bf86f70c5a2bd45618ad90e120bca1bfd14f00121c8c55983d30c6a37bc553437b820e20642ca858b044e414472788e123da0fcc61586e906790766383870903b10dd63b38225225d0db63c387b913222b321b4cac115c626ec1ca878703fe225438387090a2a44ac13c84690066218c2b6904c8067218482b803281072b3c57283950696020a1adcb3315962b8459a839506961e1c0ff903f0647426c45a40318da200c2138c6bf0dfa0dfc09089090273182c09c410790d6041c339416382c60ca416641c18c1e183410f802d12ae12945e2876682a701ac119926e820f041c94c41398c4a05e47ee4107820e04e402d82ab02a62bd457d8af7094e1b1c33480570ea22e2c3204153820e016c09c889102423b040a98b3316821afc334860b107607043124153820e016c09c81530ac22cda0a9c2ab112211cc41d89690d8e)) (q (ReplayFast.packedGroup 6 0xc8439e825f19be30c40c2895f0fba16fc31543af88b23eb41d747c7844e15642cd887c82b7056c55947bb8b8a1ee63798aae859340143798adc82b712140ad89b30b8a2adc5548ab90da619a419b882b10521c1c73983c9220d056e1a381d30ffa1e6440389b30b8a2adc55487ef0da60c1c5c58e731106022c8c383fb0806021c11f88bd125a24342da8f1f0592188c0e888610c1e487c0ad84351ece0f9a3dac6fd0d86300c1558a628f0b16ec34e8dc50be90b265538ab70b8a2aa48a7936b089a28cc75188071eca16bc12a82c88447441c6e2822319bd1dd629f86488ecf207411388a713011d5e39288ac80db3b3c828881900da46344f544538b9609dc22988928e7f363423092fc87eb49541fa87d31c2a495c91c817f13d11cee1a387398fea109a009c01310b911be009846e8d2f004c34b44bb802612ea044c01301110a9600982a486af004c1ab44ff802613fa358c0130d611876009861c8423004c10840a9802602a2399c0130e751cb600994508e33004c44f465d80261972098c013026103ee00980fa8e17004c7a546ff80263d3237ac01316f91bb60098f9c8b73004c2dc46b980261ae2375c01313c11ba6009936c8dcf004c51246e380263302368c013170d1b1e00993c08d8b004ca5746a980264b6230dc0130c351a4600986908d3f004c7ef469d80264b42349c01326151a1e0098ff68cd7004c9a2466780264fea325c0132699191e00993928c87004c9de464180264dfa218c0130861019e00980668c2b004c52145ff8026278a2fac01316a517c600988c28bc3004c56a45df80262bfa2e2c013157917060098a868b77004c5a6459380262cea2c8c01316b5160e0098b108b03004c590457980261bd22b4c013168915560098aa28a3b20bc5c942579bde095c2f0451b8dee156228ac22707e6328c0bf850b859a13ce2cd85588987004c5a6858504f2248c12f896716a64c2c763808519bd12f63eb8cff105a20bc25e90cf088e295c14ec29d01a512f63eb87870b0a33fc48f8087081224cc46888828963129c254c405215d129e41787d70f0e161441688a3079240ca24fc81d044e1ad48288996884b1c7c2124491943e442410f442b8856307223cc86106a6046425e825f0552379c4b3899f05f911ce22686471129112e386880e88771ffc4d8431f80be206c40c82e30fe6463465f8a1a85c7206c1718853063e0d22214c59d1041109e0f5805e882f18443868d6718420464155854e84a71fd412943fd93d200421f6c6110e1a44942b443d79182520c2a043c3802604844f18755043e172c80e847282cf07dc0b343318c0a1fcc19843c18e6a073a1d7c9ad24a90e360098b3b16b637b44f192d113122c8212dc53904b616221b4c23900bd0d560098aeb00562b521a0c8c103f2383444043199916337c883831909790cd6113844a861f12f452c42b18d92103422b42978e3e19ec302948f0efa1ad44609490852719ec302948f0f0a27c42a0426591820d1c1d78543056a099414b930e804b1e9c17b802484571fd485d8d3f0c2907f608c8a6883e726cc22b41d3802611e20cbc71f0429059e20a850a827b23043f986051b4a2614171833f00ee20e40fb82ff102625fa09dc16d103a403c41c412f91822542073c3470fea32a200bd2df002721b400b8013117645943f380e70dd61bb41a280ed8eea130a073c0131176222c4aa84ad055902ce0bf801103e21302055c70d025e3072052c34b04a235845d191b901ce20dc2ff833505fa0894149401790da005a047c539003a351a00bc39d10d6005a03cc515168d005e03c84d9157e005c0558ab3156a26cc5538aaf011e0292055c07909b202ac05981d3115d02ce055801700f2136400988b9016e010c20b80b301da05fc2f6853112fa191432783d1027604f426383450a360ff2076c4a9002502ce05591dd1ad63b8ca0e407980fe2afc55980790c16004c076841707fa1af4846407980f202cc066cecf1a8d02ce28e8abf1566147405580b7010626cc009848500fb1bf4448883b0556300c35f860b055e298c7ee869f17162dec059858311a501e655986690a3a2afc28e8ab300f2201c0414079957e3b8c6e0401790da004c45c807900fa059c20b84591352129c7d680cd1b6e2004261834505c2373492c8017033e0ff203ec01300fa059e03c843b015622ba06ec6510a7213cc5b78103076225e47554079802622e406e8079082e11644d484a70b220ec44e48db7071a2004261821d068a0b8203cc16701ba01e41b1807f15662afc5af80ab0026121447280b715ce2b74308881111e5059e06e80ab09b2033445740dd80f2004c02a80dd02ce01f64d484a700fa20620b3cabf156603b65af80ab0026121405b81f315b9037602a80ab06d222ba066c0131172105c22c89a90b22059c0b683b103fa0ff426183450a3502ae435886d002602ac066871b157d02ae0cb886d155e033415880dd01da184400988b9032e0d04055914f21e608ac5ce830f1bbd0d060668abe8563033494c874f002503b64368055157d037606684d9253103360cb801300f203746c5886d019a0fb448780130fea1a72066c86d032e2abc076870d0c22033400980dd1b16065c44682b1068215e48a7886306aa1e249354355a7c22b42076c0cd111a0ac406e83410026362c1a388b9032e) (ReplayFast.packedGroup 6 0x1814460877b0a820cfc3fb400b80160e7202cc6f71fd1002e0e980590fd601b4106830505f60974392816d001605b4392809703a61054302881d0dc220e42ac8301009e0cc412185a086031faca18425d85f61fac12e830310720c0428780108607097419c830284cf099c9704339860a1fac39084e484bb10543f5860504ba20e442a833906864e0c4be87c484bb181412e804f04860fe212ec25d23a21c84450826306790bee20a83050fd610ec392816d05f6002e005855885f707bc0b687250fd61814344877d1072403c23682fb10a910ee3f5843b0602004418188390a1f0ce4429877310a90c0e3f58011060a13943f593cd0a7d0c0620a83050fd617f439084e51072215418082fb86060bea272c00b071510ee30286890d820fe64be83f8882b105409dc45d0275105646087eb082a07dc21d441591821fac20a843b90a2214c3018c1e882b23043728415102620121b7c8c106de47c451143058fd61c7c6508c9d07f205b440e83ed06090fe63f587c507f1083655f805900da074c3cc8aa9041a10ec1e0caab087a2abc2e289b320fa195c52b83c1225622f221dcaaf1552074c0768ab9087629bc33283c18b8a20ac55789b307b20f0221dcaaf0b8a26cc126809f07b220ac1e0d07d1e7e527408c8a6907920d9641e8892841b171455481d30fd61d1c316827f14de0d94423820d03462aac9ae940d087a123c18888b486cb2aa48a78aa7089a414c51b427f8cfe10ea126c605118200e47ed8838841b1fac650871f108e252464e81f1021611f41e040ed91821fac3564059873a2afc076806d03a626cc2e28ab700b22abc1ec8657293a04640668aab190a29a41728839105644ac55c87671f31033655b83cf0199016655b80ed00da0934272933115721e3c555871f0c5a17144d98747037232144498891198610d47cc84471f621adc02c85d30bae205c618827f041a22fa126cab7079e01b40e980cd890a0d9455c80cd049a2a2a168cd7900221c940f780ff05a113e630285a289cb089c1fec71f0d6a0fb637288e086cb0d940bf83fc81db2afc076839c87cb23043fe83470a8639ea176c6bd058903b603680ed07da171404f874713662adc5548aaf07b22ab4a4e918720fa144478c81191a5e1f7411f82a904be07f43c9890d12de100c7a385f30a8e0bb427288ff07c90fb6076806d07da17144d98ab715562aa455783d9087a195c52b9187225607f21f6c3ed0b890dee46087fb0c0a39ec3fb81f10e4a0d141bd43ed9182074c3fd860513662adc5548aaf07b2195ca4e8119230e29a417288391cf607c4392878086f720e43c040ed83a61e6407685c513662adc5558aa9087a0dae52b8c130db606be8959107117903b6316806d0e8e074c07681af156e2aa4556933115721e3c3ee87bd0a1e2244449918708a21ada076c06d1182074c0d785c5156e2aa40668a8b275e2a9c3f382c50d7a20e4441834507f603b2162c71f114e0e2c535859d28a506be460871f291e1fdc1a2883882eb16ec2c185810d2629842fa415b8fbe1f7454940cd868e2304351406d873a2acc0ad81d300da2afc2e286fd0f661b0c06682c506f6344c0f940cd8d862d7c5c583ed155d01b655f815b00da06bc0e987eb019a0dac0ba40cd82b601b40d781d306d60332232c6f315e10dae2f887eb19423dc45418bb280db2afc0ad81af0be217140e987eb09f201b4066c51f155501b60668ca121aa0b3400881a302da26cc35a86bd11063b9417c8aab10e601b455c41af956606bc2e240ef96f603ba165d0d5059a0daa0bac1750b0106be242815b03a606bc165837b83d62afa0d7c1d302b606bc3f5837b157e12143dc437b994232740bf83f9012a1cc41b540cd819a1622138c7eb103608e440c8a09271a1ec45b88270835f06bc45741eb8d861bf444e8f33066d06be0ad8abf03a60b2c1a384850fd60c1c0d781eb0da61bcc86a88cb0dee2abc1b5cca102fe00440b685590d6a067c2de857883d72aa47398d9f03d506be1a387eb10aa06bc11c837b0f62154465e42cb8b120b167b88d4683d726cc5548aa7157241a423241af8fd607aa0adc15b016e0b1418585bf0ce63c8426e88090da608040d7836b0596152436c436b8c161bf43c542cb8596105447042cb8e7e0b2a0d7c48506c60dac30581ae8e7f1f1c19f82cc858b2afc55982c5157e2acc2e2815b016e19a424286d31816220c1fd88af156e2a2c19b824d0dee1bf43e38ab882b7056c1ce45bf896a02243394549886a0ff2165c7c70bda0b34165817f1ee5056e55f8ab302b60b1633485bf0b8900c604585810d3a1ba430a85491f1e280444880310f6e0b122dfc1d30f321b4c6058b8b11063b9417c8ab7155606e4642887304ee22f447b85b51e3e188c31581e1138513e6369915c82b7056c559436b88b20ff20adc4f902b60d1c24281d30ffa16fc39f85891902201c04187ed0b76160434e86150bc23144155836b10b11fb6369888311960fec3c2c6f70f8d16fe0ad84f90b1212142df873f8f721e122dfc459100e020c1fe44f982b613e455943fd844e4f7c40d881911c2162c16d859b082a0ff227cc1d30ffa16fc2e243af8e7e0ebc81891f10b2e14ac27c84e08b7f19a431683cf068e121418386d318162e2c4418ee511960fec17c86f70f8e0ebc55c8aa7156e1e3c883882903fe))) (q (q (ReplayFast.packedGroup 6 0x6468298cc882fb4aa44498247086a0eda0bbcb471666178c0b9c6c30ced002e5768675001505b657289bb15da12f4571415595f226fc57b8ad916022bd43eb8117905e037a010c02108ea11ac166410f882637d2086c3f505b605da077c4512065038ea4e81fc819b2f9421140b78cda2b1204ac6f3158d01fe07185b280e30b5441c406d903a229c008403b8e2e114444a400b8f6a2b82004c39d0016002401d815500d90026036800b007626f45458009277e0e72004c00b007601b4004809503a50026005807100120e72038c39d1566043c005806d007626f455985c515160e8c20f8485071e02dc5548abf1f5a12648f3921916be09bca32852d021a22741b4406d80fe0e740b6800b00760e3c036841f07e20f940e9406d957e01b45578ab702da1d1c005803b06c6044c0668aab1cee0e7c0e981f5155a14443ee86610ede01c438a8c8508e103360898abf0b8a01b45578ab7136605b43a3800b00760d8c0778a8b0fbe074c1ec865708ae3c64a4e80cd02322aa48c382a9121205cc37b949b155a144408b93650c7e08a43ca8f470512100c1a9944307c105ce55b816d00da0dec64740718cc201c2077c8c101dd05b61ce806d157e2acc0058009090a1eea0b4cb5f0d3a16042dd80710b05059e5af8add27d22b6c038c76f0a3101b61ce806d001600ec1c7807111820d0420f80ef868e1a8c0e94071938200ea036c39d001600240e980ef083e1ff41a3806d157e1714559868f060d01b6005838f0076074c077841f00120d1c0b487fd00da01441e89335059a1914324810b265501b6005803b0012107c0b3838f068e05a408e807102160424036859707c505a6130823080e301c4166864e82cf11641d7411d8a4214944a4903081df074c005800900760e3c0818fad00e22afc2e28ab3115e19a43fe8347060e0d1c3fe8103059a193c7548d891291037e7399069123d01c6004803b01ae2aa2005c07f001501b62908dfa80172afc03680df00e2240400540ed8b021bb460e406d957e121407683cf00e2059c3d9800b00da149c3058aaf13661c3461084170232307415590491bce05f402e80ef055101b6076800b00e2059c03681d306de09c433985c5022610740f940ed81be01c40b387b3001605a408980ed142e2afc1ce811b023a1c345574169957e149c8a7860b155e1c34382841681db074c036816701da037c0058071157e044c0b4839d013e07cc2e241698226526c37b86730b8a04760f980f70cae38b456e40df80e2059c00581d301be04742938aaf1b3e0f3455f8c1d086a21a208ec11d01be059c03881d3001601b40898169157e0e740e9809f03e6160448e8de682d31fac62a86050d121da4360922301fe11b40b9411d80e2037c55f89030015046e60e858081bf01c40e981670fd6002c03688c1137a025406f81f108c605b4219811b023a067c34b86030b861e0c2b881cb08f904760f888c11fc2163c0e38f5c823701c40e9806d02ce025400580ed157e0e742e2860b0236128c537411b8a4e182c08d8027155e2ae44158c1d1ace0c740fe411b955e1b249aa40df8fd6488c8b7810d002214b49108850812b23040fc83b11c1a025404b8498812b1fac5dc407183a601b40b3811d0322025406f824300e1037e0e9806d02ce002c08e8191012a1cac10a80710fd6328464e8d3f02d22f6406380df033601cc2cf84fd0f62206410d407183a601b40b3811d032202543f5872b042a32748d4824b079a046c085826f070e4d7c06f807300e213f411e87b084971f2c62a8247142e453c1b88aa68323074c3f58ca10022211c3e490d5279a046c3f5867f0a8a1dd208ec39d00da002c0b381d30496097424287991366171455686c90c1619b43128883030a115c31181170ade0be40c8811d0f2e22f204ac0950fd6328430f424b91821fac509416782ce0e720fac7fb0c0a1a2427c804d076a15eca18807703ea17e2121c11b079a06be08585e682cf059c55f416b8cda115a0b3c167035e0f3c00589b30b8a2adc55586c90c16220c2038409190a3fb40908491055216d42d58909212e18a20b3cabf035e002c55b8167155e241c0b68aac82cf17144d98485079e01b40e98167155a05ac22e8243049505ae2e281d300da059c55689b3090a0f3c0b5824b94de182c1438db3094615ba121c72b03e2230433f810122d21dfc0e7860303261a5a0b5c8c10cfe07e450a833f100205ac1fd90a11fc1059e12e816682db01b40e988c10495059e3fd88c102da362c0b3804f003e08348f884ad20d9059e0b6867b0ff6181446085750af6149434b8011067e059a106c8c1293607e44008540835f0e7455f85c5041a090c00581d30f3226cc0d78ab6841b090c106800a84872afc121800b00da074c3cc89b30b8a2adc55486c906062abc180825d83e22304302825c86071b2483e8c1d1e321cbc441425d8e5619ec3c14243873a171412e82430d7a002c0e9879913662afc55b8aa906032ab43ee888305f6100c2028db3117909762e2806d04861af412e915c85f7220c2029187084106be555843d1826295c36681ae8487090c00581d30f3226cc55f85c5156e2aa455687dd230e36cc1438403080a108445e424383a61e6412182fb157e0f0455442fb80da09760e987fb1cf5090e03681d3001605b48b085c4841b4584802416d8cf6) (ReplayFast.packedGroup 6 0x184316807f0e8e02e459f8b4715c6274c56681d3025711341a5812b1c5902e603f874700c202e45a789e715da2b5c3c387d7069620b487188630c1606440cd856316260e4c5448051225e08cc10b8aa4817301fc3a380610c5a02e44eb8ae5048608ec417828108ad090e0048d7d0ce20074540423b95ca2b3c226834b017a04ae8298c27025502e603f8061105a090c3a387d717de20b425890f70c5a06440cd856300a202e4119818b1cf6068c11d844d116908ee3eb8787158a13bc8978a8d044a1f8411d806e846708cc00440b994e202e412a8a3284871e1c3eb882f17de01fc24280611582438c0be824304af1934143424380121f5c3c3874703222b6c277912f033629cc0288217151e08ce1a381bf261d085e11287e110e201ba0cdc0090e3e23040fc83bb0cfe0adc3bf419180121c7c460867b0c0a0a4c3c1885709720ada0bec0090cf219c400e8a7280ff00242428061011e05f459f8b4716662b8c4e98acd20424afc8c38ded01160d2c5198ea3106a220c418856d00fd05f6030817d169e2cf44f38aed15ae1e1c3eb88231ce620b41a5882f00ca087c12b886313260ae4252417d80c205f45728b35159e20bc3698e731bda20b4772834b032105f6030862d0f0e1f5c2b290f7105e16140c0819b01be2b2c60d834b0257426c35b40d18012085c1d3817c80c308cc2c8900501a2090c2ef86410ad216ec3eb8d350d26441c76087870b0a461c2ff912b0256182c0778a1f0bde218c15488f713060d4c17e883309d601844b185b721a504ae2b485bb0fae44ac2ff87470c5a271435b82d5058a17040ea81b1036a160c2b186bd02561aa488b804510c20d6c10483e68487164400483a70b7615a43c387d70b0a461c2ff83410b8219c4121867b04ba085ca33860b01de258c6c582a9009e15fc27187a7278e0bdc11442438b8219c42dd85690f0e1f5c2c285ff0e8e160c37586a9044209942aa8ed70fc208942d8823b0be508ce1218233167e2d1c17dcaf715c6274c9c4836a8467090c068823315da2c04609805f0d7a1b244e28297058908ce121823305d3275c5728af927ee0a262008c1314ae1b6c4178ec11a6a0c544b9848e8467090c06887d717de08cc02f84b10fae20b43c3882f0c5a0a2416a82c50d7a304c4418a9115de10140e0911685ab19ec02389b50eb626c2144c009138a1e1c13e83a9097a29d4338828915de0b14277912f0d7a18ac1108e3f11050a2633d88030c0a011c90d87768467090c3c387d70b0a43dc4178bef105a03443a383630c5a2b640b684910d1606e44e28895116a08b411981c114e607540da895b10c619c40938375016a23a2121c0d104862d1c5718009167e461c1d3834114fe19c459f8207050e3fb430580ef0d92101420186230b6a4d42121c0d104860a2457242af84ba1dda144c82f0012275c1d383411502081c140c6710c161b2486485ef01961402121c009074e03443c387d717de20bc1218aed040e0d0430586c9151217bc43183530a0109c60048261945a4c3a121c7d717de034402184b1040d08ee3a48968842f002433d804728ce26d2103c009074e230410382b70525081e00488c1074e017c0bec2b70589034606885bb200a16442b48593230e41a4045817d0bbe19040ef838482fb16ec2c885690b26022c834856102fa1a4c10b81f58b7615a43eb8461068e090c13e85690b761e1c1b18507023a1f0452c8583040e1aa2068c1f523ba2fbc0688231204e08f40048787105a20bc31690f70b0a087406f84b115ea23ec0b184010a7223d210ecae10cce2b6411d865f0c5d03460fa91dd17de12140688b4716662b8c95f8669066e017c37e821681a307d48ee8bef0c5a08745a78b3d15da213c552870b105e1e1c4168e73046a070447e85ef10c61894311835300b6034210ec48503ea47745f78181043a2cd433488230106092e10b805e843b20bc0be80df09623bd410bc009074e162c4a388191036166c10e8949076d07d613e81f50462409c3eb902704622fbc10b823d95da1c2c6098b00842f20bc10b4231966a1b4ca6d4217897a2b6406f8af483eb0024242846103ea1eac1a3825b023a08dc0f9933b0f561f5410b8177059a193c085823c842f1f5c5728b35105e1b4c73990691dca20b4114821f0f421e8c3cd82a90e8a188c4498861094a0c5c18d821683eb11845f781f5169e2cf45768b47109e1c2c1a38e73104620bc28e898d0462090c30582af08ae17bc02d8622848700240b182cd0c8a193c1e8810b100608f66d4801084631e1c283811d0f7a069c5898ef7108907d6004848503022fbc0fa8b3f16664afc8c386691ce641a404582fb1106017c04182a907f6100c1148f1f03a208c463d41f5801212140c08bef075207d459a86691046017c041858b1c6208c6442894883eb0024417834708c205f425880df1dea058c16681f50c8a193c1e8810b002217ec10ac59b0bd107d600487870752141c08e87c100a22c1c123932083032b94570866715c608ec87b808b1106208c0c08b8b04ed07ce4768b4e83a703bc2588fed159a40841a5844d1466093c3c88280838f20bc06f8a99275e2b2a0cfc5ff0b7640142c885690b26178432387d70f0e0d2c0ff8c031126309c883906914663a8c043823f049e0a04496890d099e16bc17487a6833712c459a86fd0179)) (q (ReplayFast.packedGroup 6 0x2741378a5301aa4d7a0a0c09b006e136403089bd08f605040cac7f5115505063fa87c9193a435469f9239059a2f6439a8649039e031c35a81410ee2065204dc09b00c200dc1328819103604bc7e682698b521f4a132c0610f7e00da04dc061006e04bc01b823b027e136440387b31032206c2c58595294216a43e985070086090c2b9809b049e2c4c55283931f062a22127c34b089a414c84d86348487002490783bb06c2035406c88d481372b145468acd013629c2097c009074e04bc44284de84771fd486a8d3f0f92327416692390e6a09b42ac41cb8bde0d4c387412f80120e9c44289490de2528ca0f800d139209bc008803d03960c8a030c00900c200dc097823b06621fc211dc00910de08ec02f4147801218143f98689077a013431091730516148c26580d5028d08ee0308605006e1fcc108c855068627dc40d41f1866206a61348c86825f00dc0978060830f1fcc73d412d918207c4392858e80c3002403080550fe1018600480370fe60184096821110de06a450b85f1006e2e2411d8853007e0cb46cb8e65030d08ee2f8831f006d06a657693e91b2d04b600480610be200dc65a87f3137a45bc4298e2f0691018600480370fe612140fe801d011e4cec1088061025a21bc0d44095812a2b5a0d4c1a904762cf45a38ad70dc62d94887423ba816025604a8aca84233b3c01b41fd80121fcc3d787c912fa488c291803d0de106a65918b1716322b1c3e1882f20d220b4739844d20a608a4284412d951229f45388bfd14f101865768a7327d22b0456e8cf91cc2141c2748632806f00dc0fe85bb00c201542fa878f200a13640788041a1b6178201bc1fd006e177c03080550bea40142dd84d90b2601042aa87df035217043588a050422160c22089b90bee04b2108c6b10dfe17042c985df0a7a17fc30586bf0492344c3ac86fb0b5a3cdc0d241a9801221bc020803703fa018426c85690c9606a405281bc8353002407cc05501f102960d480088083018c0fe80a5006e1bfc2e0827d0b26177c03080550bea16ec2b482a50fae1eb44138041200a17fc2f084ff2286077c14e40a5801221bc0fe803700c2401426c8569014a06f63998582814b164c401804d0c16276430e83bf0b0100de0fe85bb00c2401401b87630bc20d2c02a85f517be136201bc1fd0b76018480280a50b06164c26c89b9006e1602052c0630b7608442e0848500aa17d42ff84d90ad21f5c0de8555104e1d3c2f087370c32185c05241bd801201542fa84d9037a0bbc2f042118012007463182a1058603844c7821083fb018c0fe4217979e115a0fec77900c1074e6388a52834719c454041918e3e18b43a387231b2e309c420858b1036206435b85950b36068c00882d9059e20e44bb807680c300244378060830316442c986691d8e020a0aec00903f20eec33f814c82b7025c390815d033101ce00488c1074e01cc0fb86e518ae204c4a440e381aa052a050c15b16161fa454e401f801203bc31681130776007c0508ac5136e05aa050c44d049e2e0a031c86f0011018603080630bfe16ec80285910ad216043c380e280c7018c0308181169e279c5918aed168e2c043c387d7182616dc411882f16ca17bc32b86dd17b6147410f898d01421d220c0c06303020bec59f418180c60ba403180610fae2fbc41790f7032212c406f8181033f00ec611891e83232b7456c92fb0372363c32b8a6883032bc458b8401087a0c544b640f3869618c4431406380c615a42dd878700c216042c890050bfe038e37486910173218c2f787d70f0e3ab41a98119210e461c18c899508f1018e004806101c6018c59f8b4715c62c644e98acd01e60d2c226937115360d1c460940b14fe0074a70920f060638b437086030dee14ea031c0e300c2018c5a78b2315da212c56b406381c6018403180b915ca2b3c4e58b1a8173018c07180610fae2fbc41790f709620602031c0e300c202e45728acf163624f41a5844d207e1e2403140b981c6121403087870fae2fbc41790f70b0a02e43a38181032200ec61188a283032b74560817d25f624f4a4e8a6881731f5c87b882f17de01840c080df017106460958ac6817b4b3c05e40e38012121403083a701c62cfc5a38ae31632274c37983030cae18245998c23230e07f4172882b10722d04516816d18ae01dc4a4872105fd05b62ca881881c700241d3848500c2010c07189d7169e2c6c83e86f30cae182459a8c21105e308c1e481fd183a22544498309107a1bdc5a488c1145a0adc3bd87810a760bfc0f8855d0021038e02180610f0e1f5c5f7882f01c62c8c5b285ef10c620b4611865706a6087c3878bdb0052258443288230502269a071c7d717de010c03080090fae20bc87b80df017212c402f83a704e2230419f82b718461e1c3eb8585105a20bc1e4891f112a068c4cc40b9962e16245bc80e280ff10d44a489a11129018603080b900fe285c0b68b3f168e2bdc57189d306d505b603080b900fe285c0b68b4f15da2c0456b878708020d2c1438a5721c620bc41183df07c218e4617416d80c202e403f8a1702da06444eb828915f1064603080b900fe05b450b862d0fae2fbc41781d301be04ac1448ac282db285c57289bb15b22b043eb816d105e292452b9099123d02e6030862d0b7640142c88569033e17843c387470696218c305812a80ff) (q (ReplayFast.packedGroup 6 0x311478f82770452461c4178b3e80d31214005809b00d2042c72f81130ca604ac44e80f282572a641cc8aca81e7018c004810b00d2002c72f801d0142010c5f780f3166a2ccc0e38b3c81e7002408580690016397c00e80a10136044c02184851ce604ac06386f701e6017a03ad02100ea224a079c88501e6006c29a864f02024eb2085c00900d2026c021800b10de04d4089801d02161eac0b2cbef08ad04d620d813515960e6c53e41359ce641a40a1839b159e26dc09a8acc828741a47398a81135629fc09ac08b03c9042e004886f04fa01a4021862d022600743d58bef02162cd459983c7167a2c1c5658c1b0f0e16144168c23031e0094463844d036a09541bc410b801221bc02f80090086026c034811310de00743d58e73021604ae5f78b4f168e1c2c56b83930f0e20bc871862b105a050a085c00900d2007404d81130086121406386f701e6002400d8885103214d42ca86450c9e483c09a856a81e720642ce8a6b0385031e0eb8e2d0da101d6383874480d3002404d8043090a002c03a80f310de47745f780c723ba2fbc0bb80dd00d205cc1d18aa481e7002403a804310de092a073c5ed1b59037654c83a314f901d6004809b0086121443780dd0f562fbc03a80e702ee12a40778173093903be59a84a71679039e5f780c78226115a03ac00910de002c06e8461015e0d1c1c782cd00ea0f4432286490a5638c40848381045e0ad203ac00908c20b34057809d020609ec327852b01aa031c0b286bb00ea2ef402f848d1135037623080af068e200c6d440af80124bf437840ab9512158453f409b81ba023c004406993562a045448a7d1ce6129a020c1f9028a032435c4037826217d2005c00910de002c01b8069023e136402a86c500824012034c00910de002c2c890050bfe00dc3d985690136177c32080ab0b061f8c69a86eb0cda02bc6d980ef0c1609ac9e3824f0c6a178418d8311137a123c2aa8069078502be01b800b200a026c2ef85910c8215a405585830fc61bac33680e70e8e1ecc07980370016401404d85df0b2219042b480ab0b061f8c375866d01ce3b0469a85ff025616043748d8f1dfa03240858009001616442ef85811b1e401469a85830c8200dc3d98807015e18d42aa832f1dde3bac2478221008a0fec2e083ab06c104ae00487470b0618b44e285c100a2046c2aa87f507521a0491d8c4904ce0aec0e49238823701148ba8eeb1169039e2c88ec10ad217fc2c9869d07a6077c17985e101ce17d42f5882505e1039e00483d31d8234d43d98807137a18d42aa832f1dde10e42478495044217041fd874b0756338a055c00b0b22026c32080370156307476785808157002c2c8809b0c8215a480280370f6602ac0cb86910dd2039c0cb85810bbe363c2b485ff03e2042e2fa9087048902ae005809b0bbe164480280371d823b3c34e409b801615a42c89005006e1ecc08d858301361ccc30580ab01cf17841a58e9b049d02ae2b485830fc61bac336860b278e1ae402b8db30bfe1ecc07380db0b0202ac20b40e78dd6160c2b485ff0b82014406580e70aaa01bc4b4896b0bca08a417b8ec4813715a42c887b302161d1c04d80f38bc204ac127878901e5026e00488c1074e0adc04d410b8ad2160c33687e30dd616442c990690162042c17985e08163164c2b485910bfe160434e8c5101623cfc1f7410b8b06035c081810b0b8201441e880e70aaa3e0c28388ad0bda191208dc00b0b22401401b8289051607f4323818d02350a2e30585690b2619a437e86bf078a300c3c486a110c50a262b485910bfe0a243a3813d032e17d436285810d221ba481f83511e7e00ec1ed83ef06ca0aa2144c5690b22164c83481fd0bc20bcc1c6426d8c1619a437e86bf224a0f1206bc0d7059a09a20a0c435112a2c8c5b2922e8137026c0a0400b801221bc005805e84d300241d3838917fe193c2318efe835b2bbc3f18af682fb002446083bb10ee07e419f83451026130400881c90e4a051429d80d928e1050600483a7145a14ec39287210935026e004871f074e01840068c570b1a4402030d24513f1002e04d800b00c201e43649359182620bc4df8aef050205aa03cc67915b634c4571400b801600dc216809b100e01843d9809f0c1601e420b8b030cb22c6203cc39305662c8a00fcb130726182c3648d368017026c2428037085a01840058079100e182c3648141003e2d1c88b8b12803f1b2430587b3003e093c2b98ac519ea2b320a0c17d15b633d4571407980c2351c3648079105a20bc3058a0b08ae0a0412b400b801200dc216848501360d8c1d3800b118228b47ed93a11032206c16f81ad27724eb2005c0611a8e002c364888305f2182c505845702260a040bb40af92ba002204dc0af006e0504030881910363f341348009006e162c057806110323f342ca881b110a026c0a0826d19d622b40218161007a1c9435a80c70d7a032406a93591826186c6068aee815f00dc04d814104da1c7c05784d9006e201c3d988851032206c2ca804302c21ad435e888318261b9c1278b00815f00dc04d814100c209b44e2857300861c7c44288191036162c2ca81610d6a1af441c93591106304c169882d080a2bbc54880af1de2445c306802c82c3162c0b08077276a0b4c39a801082c3162c0b093ad02c909b626c82658be20c7a0e7c0090d0a) (ReplayFast.packedGroup 6 0xe848ca8a72831719c453a41678012002c37780690c5a09f43a38bef02ce237c0be83a112e23214539878709de20b4760843d080206e429980250d6e06c41f0417d95b22bdc3c38bc5105a20bc6118533123e231c1e48007041222540d8861282cf0b5433d8663283626d20adc7d702ab29fc1d08af6826b0e8456c84b115ed045629b8b0080d32a041d08af8803700e40058069003602ae2ef839f0aa9006e005803900d222a400d80aa81bf2a4468a8a988157002c8f288dd01271bcc57a401b8012002c10980e506521a1400d8d6d1b0a413a034c03900d21644320809301371a7444a4093801201a400580390bbe0e842e085bb077e0ca404e86850b06091c23f87dd0126141c62d80630ad101a6004803900d22d7c04d886f022901a60048069007221bc00580df0f560efc0aa83a1015629f206fc6c917de0d5c11e90270ebe20bc4168fed19fe037c10e406980720a8c034809b00c6045611887d7204d026e0048039046208f404d886f204d026e6408787105e20b467f8585043a037c58b8b79017101a601c800b00d2018c0aa83a114e63e2453e4069801200e41df83290d0a040c166847f0c9e071453585588073002c03480390b820e8c1cd85550bc2026c004834704c1026e00480690b76002c01c85c10746155443785690f0e0e6c2f08591200a17fc2428593011641a42b081f5013500e600480690b2240142dd800b071e00e42f08647073215544378569022a0284374861c822b044c2c885ff0b26022c44a87030e12063a01cc0690b76002c1c790050072160c2c8811501b604944838580822b00241b180690b76002c1c790050072160c3ee81130b22164c0b4809d0d0a225c123843519be300c44285f4817b00242c1859306c616ec3ee81130b2221bc0b485690d0a10d460181628073002408985bb0bfe007403185690f0e02f4289949b007204942c086910dd21bdc35e81ab10c6419c7ee835306a2284205ec0090b7615a43c3823723ba00741b185910bfe12142c9856102c6022c04dc5810d3a04546284069801602f40348105026a026c03191dd0a4e2fbc22b83a3153a2a6c2588a8e80d304d404d811301de04d403480bd0072018c005838f01f6036606c85bd10310366004920f0d2e036440d94a106c104d600480bd013601a4460800b071e04d472f8653003a07e4029814d828638cc262920f086a53543018cb91129050e004833f068a045c41c817d1b8614ea09ac00b017a0e3c034809b00e609c2096ca9b074629fa039c009024a01cc460833f068a045c41c80770b1e04b425980110b1a06640ad80c30cdd04960048a2d118207e470681170f021b8441c920f068a21da08bc72112fd03be04f82b0817b01a405e8009068e01a4460800b071e13543cf409b801201a4460800b071e026c0778e5f003a19fc0fc8053021705340808a15067e131c90794d51fc103be004809b00d22304005838f145a03bc03180a703162142053c00901b6013c33d825d28ce15fc08580130b86483c34b80a72955042e004867b04ba519c06d804f0afe2304a478c890a8225247ba8c5709ea251a082caa507462a22077c063040d026e004806900160e3c437809b01de028420d860b0d92362c93080790c46009c22b839b09522b3c2538acc8143002414f879f01420734241920f0c061a62077c06900160e3c38f80a1017b362c0288232814300243e7879e81370d1c138806880ff002446082b7114d01a6034807f01de018c004800b0ca6397c00e80a1017a1a0c04d8bef0732071c56640ef801201fc034827d10de03bc00e87ab01362c4c5f78b4f15da2cf456b8b23168e1444739834b0f0e1f04431882f105a09544d1409b80122d7c00e87ab0226026c59a8b331596306c58b8b070dae33fc6c885db0a9903be005813514e60e6c560409b801202f40458b5f090a002c089801d0f562fbc04d8e73230e41a413b835d127e3c7c1d28391069611347b2409b80164fa456e816715b622541b38d9480ff01a4242807f0136018c07740f3913a05cc1d189ae81df2d7c8ee8bef01de239436181730ea22d3c5918b470b621e1c08240ef96662b8425480ee8137002403f806910de026c5a789e7167a2c8c5a38787105a041204dc00900d20d8c03f886f068e09f45af848501362cd45998ae1139e2c5c3c387d70c221c3443188951e3217bc1a98451089e0c3a04dc30702e61f545f7407f801201a403f886f167a2bb45a78e73168e1e1c4178b652592072c431407f801221bc04d8069090a002c8ee8bef00fe0374164814307462a7408b8a9a80ff026c8ee806916be2fbc03f8b79166a2ccc5708b170232308c417891e80ff026c0348b5f23ba2fbc005838f00be05b403f859d0b3600244a487290de23dd4a32407f8012483c24280f3040a01fc1c583612946263c10c409b801201a4437809b166a2ccc59e8ae1139e2c5c3eb882f033d026e004886f06c601a4005809b168e2bb45918e73105e042c5448b650e164b242f7815920cd042e4f3827d090a044c1d28b931281026e004806910de026c005838f00be042c2ce859b0012118409287650de1042e0048125021600541c589c91c9a1bc2085c4610d3e0b7c41040f38d7a15e40c9851b066d026e004827d06c62d7c242800b022608dc1d287ab127e25044a1891517de0b248348e7303c6))))) (q (q (q (ReplayFast.packedGroup 6 0x89c00d8b850ed610d43c28894803700242088514801b0024005823708220eec3cf8485005612ec05e9255044e017a005c00910de00a4006801b0016177c1d085c0801b0024437800b001a00f203cc0b702510036005801b001a00a4021400d80f203c40064079811e003426c805500be01e2047c009001a029422480f880370024437801a807b00f4006401b801a006c005803d80aa03ea00dc00910de002c01e801b001a1de401c403d801208dc00684d900aa1c6c4378d4700be15a42c181fb0b2500a63bc800c80371d3c0064017807a0022006c00910de002c00b800d003600a40478b6906fa010c0a3819500bd023e0058b6904560df2014c00b001a005c014801b0be22264047800b16d20df4005838f00121fd464e8d3f01aa024421888531bfe0d82048c7f510a23284303408f80162da415e8898802f002400b800d0016023c72f801d012607e446080530ca60244089838f01de0532049c08f001a002c3418017090a04ac3298091012a0e647ad408f8036094c00680170036018c04780930f7e017a049c5910c8e026a047c0090036018c006800b071e0074047800b001a017c01c408f811e0d1c3fa855b1c95023e00487f5253651f45de881a80eb11dc004401780120034005838f002e397c00e805300ea23040fc867f021501d6004886f0012002c00680170256024472f801d00a6006c1c781130ca61a0c24287b3011e031c07987090e0e302c02f8075100e221440c854f0b3a1654184801103da04040a2835f0486206a048c5550732178200bc00900361fd41a38017012223040c68051037e216a048c00b001a005c01c801b00c60d1c3fa8135084d00e62f0839b0b81005e00d8063001a002c1c780a1007200fc00b4079837a15a201cc009046e00e42c98647180608ea020c00904c6024201cc00900c60d1c11b8738801b00244378009001600341c7801b007226f402082130156044c03c80ef00be22142e480a303de03fc1c487cd04de162c06a407980120e3c3f9868924461ebc0f780ff02924fbc06a40418072002c006801b137a02ac8f288a901be0e7c04940398012003400d800b071e00e4109803d9d520ca46b68d85020630240e7403985ce0022006c00910de006c005838f001a00ec4de8041103e013c01c812d007a320405c80ef00f220bc140403d8012061c04b84630de2315c01e84f50a461282020c01b00160e3c006803b02260f5409280ef00120f54375800b071e00ec2c0812509be02644de8053013e28b40208cf30d7a14ec6e9943b19d60e04a328c571c924d2407d40619e12010201dc00909da14c43938ceb04d20184084923118ad003600d800b001a26f401d8591020a0f54031876a80770024437801b001a26f4005803b200a00e41ea80b10b0500ee00d800d137a2d7c242800b0076037407980b9825e017a01dc01b001a2d7c005838f02260f546408457007622544de83d500a6143426f80b92772206402f40b980121bdc0a78e2b09be02e40a5946510ea165c2ac40b980121bdc06a93030a5a165c9188579129d00ee004800b071e137c21a94a317fe09bca32852d0b8e165c2708505025e169c982872f0e99003600d800b00760bd4006859113ce2bb455281050746040c22b80d6801b006c005838f007602e401c801b0076002c242838f017215cc06e813507a203cc0068435248a36ec44a400d80120034a518bff01ce09bc08441359d9e006a05cc0091d5238ac04e8103086a225437b923480771fd45eb834704e900e62aa83a30b81006e004800b0072006c50b8029007621bc0058129026a0e545608acf136e2b1c56693750f0e02e209acad915f22bdc56187870e0104a607b839507d500ee004886f001600ec02180b7240204a41ca8acf136e115c0c8805e82530024005803b16d20df402180b70cfe09f490089bf15f22bdc3eb845702b6188440180fd136102de1be8b69022a159c1ca80b6822b00243108803025100ee316800b0086018c01d40438bbe0e542f0403b80160db401d83950dce1b44441403b8016480456c89bf15f22bdc57a8ac30da622545c58707031d00a64e38b00803700e4005838f003600a410988a90676479402180ab001221bc005811518fe00ea08aca9d073e2be201dc00b1e3200ec1cf8d8f190a2a6c154949d0a3900ee78c8ad915ee20bc8c3803b105a527446240438cae4792014c00900360d8c01c800b04fa00a42dd85910bbe0e842e0808d0dde018c2c185810e5a15a43d58f190ede0e0c3c380028053002401c800b026a00a4034811500861f5c4378154808700244378c810a4e002c0b383a115b22bdc578882f0076010a0b3cc810a4e29e453a8a7f105e059a021d49d123d00a6004813504fa006c01c8113011a018c3d5802901de010a014c09f19022b945a78b3f16362be49fb84011a6a20bc41686091e7e52746c78cc90bde00a418b835307bd010e04f874700862c8c5a38b1316ca14449b2878719662f6c0d381708087027c640815b190a010c58c8b091e7e064a021cc85013e1e1c4168585008610f42008ec102fa064c4b681b909de06c401283e083271d1c6c7854c82fb20bc640809f1606059ea4e8d8f123d056e0be8aee826b00244378009001600e400d86ef00d2056c004800b0072006c377811500d2059c0c98bef026a115a0c9c00b0316) (ReplayFast.packedGroup 6 0x1984824401f87da127a00ac00d01be007c03d811300160054364888300be0fec11383f3006a157c04f80b8802b002c00a80c71105007e06f807b008602c400f805302261b2407180b900120eac328809f14320274081832901dd038e00483ab0676038a077c26f1dfe267206fc07b00860034089800b079e14f406f80ef01e6279c5a38b0108ae182c3648657105e06e404b882d0a3a2d3c38e823512b21e1c48685d110c6134c19940f3801a14f404b8009001a2da408991dd0d92038c316805f17de201c0798af715362cfc566920d024207fc7f68443209a333411f834f01e903ce0068b6911060be4089882d01e60484204851d123e2364a198a9d0c6a0124775889281e70be400583cf15f22b0c39e860b03fe3fb43a1818502f61c4c31486a502be0aa2077c0df00f6010c089800b0122039c0718b2313ce195c22b40e3801a044c364840d01c6115a073c009075602747548103035e074a071c6c923ba0faca15840d1106102417c8121190a247c248907d1631037e004807b0016017c113849f0dc220e48888e34818f017c1fd8071844e01c424f4015802a002a058c00b00f6017c11382d10e4213ca04bc33100bd005600486bd00be089c00a409181220022038c07107ed01ee089807b012e1b246a380b8814b2b2c22188e2812f010c03d813f001a025c0068113014a2d1a03dc043001a044c03d8b470c7602965528b0111522cf441689e70e16213c41788830372147410f88d912d60a643d28225094a188a03dc00d0be2010c05280b100f61fcc171805e80f71b24006811323ba220c17c8bef076603c422b826d0e2601ec59a8409123d02c6004800b016202463f9809081631b2408980b900120eac0058b5f095e017a052c00d012f029404d4091a44611b4676407981be2a5202ec46515e9010e006811304fa025c02e85ff0bbe15a42c880790c1602442c186eb0fc619b488b93c70c4e048405880430dda178460e8893184e102c421832a8163002430586ef137a1604386868681230024005807900ba16442b48097077a0034026808d10061a24302862101ce15dc26d85f501da10bc6a480fd01c501e6004805d0b2200342ef8097077a044c2c98079180610d437684431b3a1a140b4407980ba164c2c88097001a031c3768c0280bb025c089805d012201e44f3816b162501e608980790f56182c36484f70456027a03cc113042e02c413e800d013e01e42b3822b026e35f45f784bc8163002408986ef01dd024602e80970226013440186890c0a15dc27180b10122279c364845726aa045459140b190061814344804d0aee138c05890ca8123200c3028689009a15dc31084db1936051c08981650012200c02686050d1215dc31084db028e0234006811502520fac72280f70efa110c42a81d1065a125202ec05d012e351c36481130171017604b811300ba02444f3884f08ad03c659986fd2685035e3eb8b350dfa0eca048c00d0d9209f408980b900f62d7c1b68669139e2ccc15e80908173182c27b4097801a002c04b85ff0bbe15a42c880d70e8e01b42fa80e70b061bac3368825104e03c437691070b7602e43748581222e4f1c42640f1801601b44e289bd02e9039e2c881470c4216ec283828c81af164400685df0bfe044c00583cf0b260f4c06b804300d71bb42f08c511126309c21f83590b6e44ac36a806b1469035e00480d70b061f8c2c8811306c626f406ec16902c616ea06bc5930b2200342ef800b0226031c02186ed0bc20e341488ded18a2224c61382bd0dee10fc349833506b1031e2c9800d0cd216442ef89bd077e16ec05ec69d112a11140184097812e002c036805e81731fd413f406d8012530c1138839002b0054036859511dd02de38f838a8163051c08a82ea812f003404b809b80be024e005801900eb002411380928033002c113801900e9025e0048097013602945a389bd0ed6058c5b940a5803a017a04dc7d518aa1eaa04cc009045e1ea200ec00b044e35e400c801c812f0174401800d0be2017c014c0090016089c049800b044e00a403acca307e630ac24085590392167403a88e081270b744a987d12221024625e8b3480bb003440186b30be2017402f4061a57e1f5c321405d8016089c01483f308da00b6a6580108053002400591110c02214200ec00b044e0fcc21a846d112a004437b84f28033002400583fb2222220c3a686bd12210036004886f0012002c1dd8411001a006401485910aaa15a4033801d00a61bac048802d03f2230443b88010982117450a858100c2050a016c0090b06002c20885930e6600f42fa8131104a08841b080c91dfa18ac306860f0daa00b201ec0090016104400d8227071a49542f0401d8012002c00c8591090a0f3c00e83631f5a0f5452085810d3a16ec78c8cfd112222540d9884100b900a6004800b001a00641dd8411022600f40298091005207e446088771002130422e8a151902115c0a140918012002c2088d47013e07e4460815d1002040450a403d8012002c00683bb0822007422c83d500be043c6df866f204604ca006c00900160eec2088113046e1e7c6a3800d011e00f42ff85910ad217842c185930dd61f8c1c687331bda006c2fa84d7104a04c441384530442087c1b086d5145d023e00483470822301422f88b3279100f66a3802980be085c004800b0822)) (q (ReplayFast.packedGroup 6 0x13ac14980250fc2160a03dc00b0092009c22c80f6807b201c0038591001a170433885690b26020c01e406d886a02c437640078ef2001a013c00d00164954a3f80910186528403d40218472002a003c00700bd00660068b0114ea2b0c2258af0800f001c00688070ae60064036800700162d8c013802104c901b600680070ae6201c0138019000e01ae4de800b00da024a013c02700bd0196005800d00761c7c35a8d5114ce0cf4327853102fe004416b80e6809701241138e4f021900ee048803a804f201c00680070ae6002c00c801b0229001e3bc805f100e003401385270032001a00ec51d0551001e0058227000e127c0358838800f012c003800d04262fbc0138527003a2a945a38b4f15122cf45808b230e164b2483381b90f0e2dfc8a987ad207e13ac05a83ac8097002c113800d004e001c242804902161f1c92a80dd0dee045c21a8895012a2a945a78a89164609443674027900e012c0328019001a1b2444182f917de062c20480750136009c32d409b801a068a03ac00d13dd0196005822707fa0192035c06b1c6901960258007001a2fbc3168539003a2a945a38b4f15122cf4580870b105e1e1c68981e10f5a06e40e08759222e17340d2401d803a026a025c00b100e006c025810b055e201c00685630031012e00685390031009e090891e804700341bf8b170e1a2cf2003c05f00aa001a00cc60b0d92002c1e7810f1106188c2048407004e43242da8065046a259c4869097099a0332003c05f020a0494403800b000e01b403a804b0031001e006852717de002c1e780fd0c161b2486482870206115c0dc84070c46032c2da8023117a019411a80070f2641144b3890d0846175c095404b820a0034092852717de002c036801d16ca2d1c5a78a8916462c043858b3d25921894251882f0096445c0ac878d17b60fa2092c62d100e041413e800d024a04a41be8bef0d92182c14382f9025a115c08790c91f4206e406585b5117a14041169117208a1e74275820f12b60d342e887c1159d04b6006818b0ce22a2453f84bd150104a60928807001600dc0d791210022171c0948bef00160f3c364888305f2182c0878fa1037216d40328235117a259c486904509d604ae2c383328253002c01b9121035e003429c87770ac504960058105044e01b403a8019023300dc0d78d790a160042082c05f001a04142938485021e0456005800d0a4e012411387c724aa037437b8140820b041402f410b88b60b6c0734105890a0034082810b021f182c364800b079e220c31182f9004e16d412b410b8a72362c2b141058036002a07ec00d160229d4578844b01f9040e00686951636105c5a740fd801a002c1e78b0114ea2bdc5788af91fda33fc332842a81f71c4c22a889480130adc00440f98baa002207bc1e7001103d60df800881e7528c00440ef945a0022076ca410011039e837800881cb21dc00440e381ca002206fd2f9001103765c28008811b023400440d581aa0022064c6850011031e5158008817b51f400440b9a41e0022058d23b0011027604e800881574444004409f97fe0022048c3a7001101ee1b0800880d71064004404988220022021c3b9001100de1d48008806b0eac004401587760022006c00910de002c00a81230016005402a80a909b2003401a85ff0bbe15a42fa85e10d8a164c01b86c70b0218444318b7b069e4a3483f82410a0e010c2dd86f90ad217fc3e488270fe6160c7cf8eaf1191010e3eb880c806f00d42c9801500aa1b1400580a90bc217d42b484d9006e16ec76781bc806f00342ef85ff00160f3c3eb91430c161afc87186690c46218c5bd85f709d600cc17e890b02f204e201ac7790029008641c849e802b018c0068113008600542ef856900ce02ac2c8804900a6160c375866d004200d437685e1184e224c01b81210c161ae460e93c708160dcc92640378b0619b400685df00d600340558555112a1bdc2f085830cda002c33f807b0c8a1924283852f01c20f2c2a5837700ea0a0c01b40358b0619b43758569001a177c08983630122048435c80c9006a19fc2c08f3f183a1c3482484451e721e52048c66d001a177c4e2806b8dd2160488b93c7012100862c1866d0b2200342ef81130b261ccc1e980210dda17846288c27112610fc1868efc8043164400685df0b260f4c2c1866d0226002c1b1806b00421ba42c0869d0c2a3bf461082ab124d01ae00483630b22044c06e4049802a00342b48043015615542c880670bbe044c03580490dda17846138895013e0484076870d1d9e16ec6428787149208fc87180f4813f003405585550bbe01242f091df0bfe044c03d8ecf0d22160482e80910cba33cc20584eb064d02463a385ff00161af424f85f5104a209c426407b801217842aa800d0bbe002c2dd866b149201d4113858b01c2139a024c53d001a177c089800b079e0d8c04880e70b761a443748581190a1e1c610811904ee09e4843886311ae012404f807b209202ec3ca409f8b021a442ff865d19e602d427581e911e2082c14a407b8b763214154893912520d8c3a3800b079e1af436f87670312060c2fa8693092e3eac5e0848680d700540068043015616442ef85ff0226002c1e7859307a601ac00480150b2619a400685690086164403385df001602442dd818102c602f201ac0090756052c07081030b02) (ReplayFast.packedGroup 6 0xd540168d8b00560e32003c0630ef2017c00c80050c7604fc012800d1d9e15cc0108213000e01e402e87e5257e4b0c3b040218032001400680250ae604fc767863b090a00c472f80070046008200cc0630ef2017c0178105001a00942b98005007e26f41be80191d9e06b40148d870d92001c1e38fa08033201c01287b3001a15cc20b837d003229e46c38007004d00be02f810500d60092016c347000a1f54021800d00a20afc05e8025141a01040058049005a1d74170821b02de039c9f693a4805b1efc012402383d6008a014c005001a29fc3f18a76804f003426480a51679009603180270ef200b40178025004e00a402f8007801a4cec002800b100e007c36484571f420a1c00385b50f420be445e4029801a00b40178025004e4cec002806100be220c403802905f20a3c83e8cf3293a1e8445e402d800a01d43eb809a805300cc017800523ba1eac3ea85f1005a00a406b80f0805b00143ea800b006e06bc890802c805f00143d591dd001600bc6c5808e805f009c017805e806707cc002402f890a001401391dd001a002c1e7809300c214e4017828f19e6220c2da819c8063002c024800d08b249544e4809e805f0034013800b000a4774049853900c2121400d860b14163e843d08176804f00142b487d70b750096002800d02aa1f5c034400580c60012007c247198d001e30586711231001600680070b8219c4005800500aa02a426c860b0bc217d45bd85690246164c23786bf104e016c7d04005800e15a400685c1000a17d441286710bfe209c007821f019e00943058026801f00f40178031000e164400785df000a17d401c85690b9609dc44888930e2a24c43768581147a160a012c00d0066001c2aa802f0062170400785df074219c46ed80450b061fcc0cb86050b02440c012403d800e00cc2aa802f0e8e00c400685c1001e177c1d085910ce204842238d8f112622542c0811b032e160a019c031000e164400785df001a170400285f5007215a441283a10ce217fc00583cf04fa01b46138895104e00cc13b892f043e076c06940338bfe07540da94b902a500c60038591001e177c00685c1000a17d401c8569104a1b1433885ff00160f3c2dd87190d26337c2c28dc5220e330c26881b7125200c44138fab096e0c4c25580cf090e2eec34d86248063001c00785df000a1b142c885bb0b0a17d401c8dc5220e06dc04389250e32134449b8cc319be1a4c12c8bdf010900be0038591001e177c00685c1000a17d401c8569104a0e8433885ff0b261bfc01783d309ae209c01880330aa900e62228364806709dc1548969043e11a43558dda806300342e085df074216442ff827d00da224c44a883d03b100be0038569000a17d4362800f0bbe00342e088270b22164c26b83d31b0e002c1e785bb0d2633fc8868cc3010e097c2618487125a257c1ba82c6804f1b2c312402583b6416c24b4005900e001c00685c1001e177c1d085910ce215a42ff800b004a1d1c00f860b12c6001420b85bb0b023b3c2c186eb278e009c2aa867d00de141c4b587d3005e08a2013c007004a002c00f860b001e00342e08671000a16ec40385df0b22105c2c08ecf0dd64f1c2b48583222e04841d085ff04fa01b44de86350bc2210c8294005800e00342e0800f0bbe15a433880250016007c4b1860b0b22048440383a1079e1e1c67f8585143e021c12f82790552218c4c1892512be259c0198581004e15541ba8005126a110c8958832800b182c00280b5017602fc2c386250d72049c35386bd0cf6181402c40278016007c4038027006100ce00583cf058100c600685c10bbe19c44b183a10bfe1784376803322561b2c3aa402784fa002c1b180372242026412c81af0a82360400885070bfa193c2f48599021100960058807000e00342e0800f0bbe0e842c886710b261bfc04183d3044e0094013843507e605b4055402791262fa431a4025800e164400685c1001e177c2c986710dfe31141e9880701060e842b485ff00161e1c67f803104ee097c154862d125e257c012855506ea12ac1248e87122500962ef827d02321bb4069400f800e00f42fa80250b2215a403888c1001e182c12985551d362094413802700f61782013c0070c161d1c00685c10ce215a42ff834d069e112c28085810d960634387822913a2160a007c8c10e8e001c36285f5001a170433885690bfe002c09d802716ce178401c855521c62094413800f032e01942c186eb02621af402290e1044a188c2528968801f00342e086710bfe16043748b7b0a021d040c180cf001d01c60038569007a17d44128593004a164400685c10ce217fc01385e11bda135c2298969104e087c36a81dd019e303443d402b8fea0b2a013c00b009200ac013403d804a002c0858049000e164400685c1007a2304038809300f6393c2f082730896160406387d2804b121400385910b7600942fa8693012a230403d8485000e16ec01285f50b221a4c04a8569001a3584335824700860d1c15a82211b1604c204ac0070ad21e1c2c885ff00160f3c2c985851ac2371488382230e120c82012c00b000e01242c8800d0b8200f4460807100f6178422580250b01024e460810b17010096003800b118201ec2f0804900e2182c2b4878710c60d3400685c10ce2258c87188070bfe3fb40ff80fb0552041c17e86bd0d96))) (q (q (ReplayFast.packedGroup 6 0x241ee8673000a004c2818001033615cc0c684670e3e20642cd859d0b2a02e400a86b510720d149da80df261e00443b68bd913610056002829b14ce193c283867c802700040c6819b00a223043fa834701ea216a007c005000e1374369800f07ba00540099319086d004e0028007001e00541e8829b09b20024245830b0342004c28183971046124c00d84731e410056002800709ba003c1ee801521ea10da00ac007000a068400080131046124c00a92571032206c2ca94a10485005600489168027001c007873b0001003e002800b000e00043f984dd0da61364242830b189a003a004c007000a06840008823025e124a000c0050ea60002001c15d01c2458a000c063000a001c18582010342000425a8003002a20bc4168fed000e002c00284370d163072001c005000212d410081a10616005400185030016001c364882d239620bc0128a1f043d000e00280150012004c00180010402001425a81a106160084011848b05221c4c38881ff000e002c364801d004b377400340238cf600dc02391210eed008600280070d92182c01281a0802700140058007000212d410081a1061600240108503105e472c41680150026122c681883f00460014148830a80471c4c15481b90451005600480150005008600280090006000425a8201061613ec245801500421c4c3888005034207fc154800b000e06e428e4021800a13ec148848a802b00140104003800a008c0018503000200540d04023800a000c2818001096a3c84011840e802b001425a8f210b720014003800b04020c2c4168437239620bc36e8229004e1c5c38a82a8802700d419d4003800a3c8410081a10f0e00a42458003210a10da001c0050002000c0148013001200ac00a871f016e1ad453594628057001400a82968053001400380010006004c00484b51e42006401180270dee00ac02884331a9600dc453838b0d6a1674a4889c919ae00a499a80108057001400a88030c0a229c1c586b50b3a27242658029806e07141428734804f00140a84023800a001c0048001002612d4790801905aa0bb46094013800e0014006c4b5232a3c82001c00500120c2c00084b51e4208040d08787001a10dc30485d9000a1824089827d03420d8c04684670fb2144432a8f191d821c5c00281a10f0e000c31e400d800a001c0048001096a3c84200867f050e1c7c0068013002b1af42dc40138cfe1092006c60510061884026857709b610bc64d838a801300142df8001800a068418582010012003446080010046140c3ed8013002a124c0138d630915005600284370e1a280423388c1004e122c00a902b05350056085804911820054a4d8e4d0165009e024809108b203b4a3f9255097e1304a5080c301f1004e0028009001a000401180130ce60014003860b0d920684012804907ae042c460801522d217f40594013800a0124106804f0ce619ec12e86050092230408583d7052600443c180130a4a07dc03b85c30afd008e00280930ce50006002800d001208040d0878706163c8430580230a06009c21b870d1402119c00c800100521762000c005061610dc386820103421f6c305829b0a4e06ac01586370a2e472c8248fab000100ae00280070016080421b830b0e1a0684364860b107e2104824862301d213c42be8fdc805318144608dfd01220362013c00500460024305800d040206843c385d9000a001c0d0860b0d92024405380db0049008e0028009001a08041a382710045009600288488047001430581a10f0e1762006c00500120c2c26e800d00921222006c005000e068400484dd0d860c2c37e800d090a080479080811c5a008c0138113004a10dc2c48f191aba030483482ab0f29009e002800b000e137429c8172804b027406280e28047001400580070616121426e802308ce096c0b94023800a015c0d0400d800a06ea004c005001a0084002800d040206843c3830b1e42008c24581110012140c012903f086d00960028201000a11340cd897b053500260028673000a008c006820103421e1c00484370c121762004c8c100860024050871f016e01fc35a859d07fd008e002800d0ce6024407788c101a2215c1a380728043007c339400d800a0c2c26e800d000a0064113801b01ba464421b4019800a19ca006c00509ba08041858f21001a122c0038005034220b40ff9069011609dc00280070016068461189f4801b001c005800509ba121418586d3001a003e2c4800e801b001c006805f01222214057894901e63dd41928429128d00360028201001a119c0ab8019054e10da00cc461110a02ba006c0050016001c26e86d3090a0c2c12d800d001f177419b400d800a047423082cd015e17ec10a86728017001461640079012001603180070016003c02a80a90bc200940918593001a006426c85c10bbe001403385690fc6160c34685811e2e25347028247114a038421a8ccc801f018c00385910032009400280670ad201b43f185830042003c60e85290b01003e01080070032009400280670ad21f8c2c181a90bc201b42ef800d0b821f540cb85730b021ba4075800f1999008600c8025000e001403385690fc6160c0d48ecf0de900660318019000e002c01280ad0b22121400685ff000a0f3c03385690fc615cc2c18d8b0b2601f4041401980c6002c01280ad000e00141e780670ad2) (ReplayFast.packedGroup 4 0x4eb4357400b800a001c005800f02ae0154185848b00121b2430584dd0dfa1d0a007c007000a003c25a80090d9200040ab811f137a022404b846707ba006400a80108033001c00486c90002005e2b98fa0802b001401a80c90aae005a007c007000a00040fe83dd08ce0024364800f00234da421b400f800a00040fe84670342002401d805709b90026002800f00220a6c00e8019001219cc002843709b20c2c00f80150036140a004c005000e003c30280010fe600240ab8097003e084200cc0050ce6001400484b5001e007400081f1000220644428fcd0eae006200ec005001e1c7c00484b50ce600660028007003e3c842008007103216542cd881b02c2428435a4011800a003c26c80090022154c00c801f1ece001c00284b51e42100408883de802b06540004011800a004400a800f001219cc000803509b226f400f88850b92028c07f81ef0f9a0e24137858b01a90056003800f00120004009c147012d0046002800f000219fc4da89b10a6214bc08083cb275a19ca007c0050b7e0026002800709b20c2c004800f002210dc009829b002a0144119850306d2006e002848b072e080a00ac005002210dc304800f0012000409e85cf030e04ec2ec40138022003c460800104a60934029814301ca0ab405c4011800a003c000818d0342)) (q (ReplayFast.packedGroup 2 0x3600280010ae619440058157116200140038003001a0022005c0050b7e000e00280070002121400588c112a20f7423380090d92000c21b86551f41000e00280070002121400588c112a20f7400486c9002e00140ab8001090a002c129804b1e4223044a8805300aa0c2c007848b02ba000c08082471c2a) (q (ReplayFast.packedGroup 1 0x1400184b5001e122c004830b0002169421b4001800e0014000800b00121b2476783dd1f41002e0028007000215cc0058003001a10dc32a801308cd) (ReplayFast.packedGroup 0 0x3180050ea6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457780 : (runProg 6 (evenMask 217) (s2457780,get4 s2457780 0) p2457780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  intro h26 h42 h54 h58 h59 h61 h64 h119 h120 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u118 := (R u54 Z2753 54)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457780 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2690 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z790,Z3952,Z790,Z790⟩,Z1485,(R u120 Z2049 120)⟩,⟨⟨(R u7 Z294 7),(R u54 Z3178 54),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z953,Z4026,Z953,Z953⟩,Z1585,Z2257⟩,⟨⟨Z507,Z3424,Z507,Z507⟩,⟨(R u70 Z1095 70),Z4101,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1743 u106 106),Z2387⟩,⟨⟨(R u6 Z647 6),Z3757,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1365,Z1866,Z2485⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z2752 u113 113) u119 119) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z845,Z3973,Z845,Z845⟩,Z1518,(R u42 Z2135 42)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3261 u119 119) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z981,Z4045,Z981,Z981⟩,Z1618,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z540,Z3498,Z540,Z540⟩,⟨(R u71 Z1142 71),Z4130,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1774,Z2410⟩,⟨⟨Z682,Z3898,Z682,Z682⟩,Z1394,(R Z1901 u69 69),(R u54 Z2553 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,Z3989,Z895,Z895⟩,Z1540,Z2203⟩,⟨⟨(R u65 Z396 65),(R u120 Z3310 120),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1004,Z4063,Z1004,Z1004⟩,Z1636,Z2331⟩,⟨⟨Z566,Z3582,Z566,Z566⟩,⟨Z1200,Z4148,Z1200,Z1200⟩,Z1801,Z2432⟩,⟨⟨(R u71 Z721 71),Z3914,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,(R u70 Z1946 70),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2928 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z926,Z4009,Z926,Z926⟩,Z1565,Z2231⟩,⟨⟨Z474,Z3373,Z474,Z474⟩,⟨(R Z1053 u69 69),Z4082,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2357⟩,⟨⟨Z610,Z3661,Z610,Z610⟩,(R Z1316 u89 89),Z1835,Z2466⟩,⟨⟨Z758,Z3934,Z758,Z758⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z1993 71),Z2657⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u54 Z2701 54),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z798 1),Z3956,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1497,(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u71 Z301 71),(R u122 Z3203 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z959,Z4031,Z959,Z959⟩,Z1595,Z2267⟩,⟨⟨Z516,Z3443,Z516,Z516⟩,⟨Z1110,Z4106,Z1110,Z1110⟩,Z1748,Z2392⟩,⟨⟨(R u6 Z653 6),Z3817,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1372 u89 89) u123 123),(R Z1876 u5 5),(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u54 Z2761 54),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z866 u26 26),Z3977,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1523,(R (R (R u42 Z2142 42) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3293,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z988,(R Z4049 u26 26),Z988,Z988⟩,Z1622,Z2304⟩,⟨⟨(R Z551 u140 140),Z3519,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u71 Z1153 71),Z4134,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1780,Z2414⟩,⟨⟨(R u7 Z694 7),Z3902,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1403,(R u6 Z1912 6),(R u122 Z2581 122)⟩⟩,⟨⟨⟨Z163,(R u120 Z2902 120),Z163,Z163⟩,⟨Z900,Z3995,Z900,Z900⟩,Z1545,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z421,Z3319,Z421,Z421⟩,⟨(R Z1027 u5 5),Z4068,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1640,(R u42 Z2335 42)⟩,⟨⟨Z576,Z3610,Z576,Z576⟩,⟨Z1210,Z4153,Z1210,Z1210⟩,(R Z1821 u164 164),Z2437⟩,⟨⟨(R u71 Z729 71),Z3920,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1425,(R u7 Z1962 7),(R (R (R Z2641 u113 113) u119 119) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 (R u121 Z2976 121) 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z933,Z4013,Z933,Z933⟩,Z1570,(R u42 Z2235 42)⟩,⟨⟨Z481,Z3380,Z481,Z481⟩,⟨(R u6 Z1063 6),Z4087,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u42 Z1698 42),Z2365⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,Z1333,Z1841,Z2470⟩,⟨⟨Z768,Z3938,Z768,Z768⟩,Z1456,(R Z2005 u119 119),Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u54 Z2707 54),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z808 1),Z3963,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1508,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z309 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z972 u148 148),Z4035,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1610 u64 64) u160 160),(R Z2272 u106 106)⟩,⟨⟨Z526,Z3470,Z526,Z526⟩,⟨(R u7 Z1120 7),Z4111,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1754,Z2396⟩,⟨⟨(R u70 Z667 70),Z3824,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1380,Z1883,(R u57 Z2502 57)⟩⟩,⟨⟨⟨Z88,(R (R u54 Z2776 54) u56 56),Z88,Z88⟩,⟨Z875,Z3981,Z875,Z875⟩,Z1531,Z2183⟩,⟨⟨(R u1 Z370 1),(R u120 Z3298 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z993,(R Z4054 u26 26),Z993,Z993⟩,Z1626,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z555,Z3546,Z555,Z555⟩,⟨Z1174,Z4139,Z1174,Z1174⟩,Z1789,Z2419⟩,⟨⟨(R u7 Z701 7),Z3906,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1407,(R u54 (R u6 Z1921 6) 54),(R (R Z2590 u113 113) u118 118)⟩⟩,⟨⟨⟨Z189,(R u120 (R (R Z2906 u118 118) u119 119) 120),Z189,Z189⟩,⟨Z907,Z3999,Z907,Z907⟩,Z1550,Z2223⟩,⟨⟨(R Z442 u26 26),Z3325,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨Z1035,Z4072,Z1035,Z1035⟩,(R u1 Z1650 1),(R u42 Z2340 42)⟩,⟨⟨Z580,Z3633,Z580,Z580⟩,⟨(R u57 Z1234 57),Z4159,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1826,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z739,Z3924,Z739,Z739⟩,Z1429,(R u7 Z1971 7),(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 (R Z2998 u106 106) 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z942,Z4017,Z942,Z942⟩,Z1575,(R u42 Z2239 42)⟩,⟨⟨Z493,Z3386,Z493,Z493⟩,⟨(R u6 Z1071 6),Z4092,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u42 Z1710 42),(R Z2378 u106 106)⟩,⟨⟨(R Z627 u69 69),Z3743,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1344 u59 59) u155 155),Z1848,Z2474⟩,⟨⟨Z775,Z3942,Z775,Z775⟩,(R (R Z1476 u89 89) u125 125),(R Z2034 u56 56),(R u120 Z2678 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z2747 u113 113) u118 118) u119 119) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z821 65),Z3967,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z313 71),Z3247,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z977 u148 148),Z4040,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1614,Z2277⟩,⟨⟨Z530,Z3488,Z530,Z530⟩,⟨(R u7 Z1127 7),Z4125,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1768,Z2404⟩,⟨⟨(R u70 Z674 70),Z3868,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1384,Z1890,Z2541⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2819,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z3985,Z884,Z884⟩,Z1536,(R Z2192 u171 171)⟩,⟨⟨(R u1 Z379 1),(R u120 Z3305 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1000,(R Z4058 u26 26),Z1000,Z1000⟩,Z1630,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z559,Z3557,Z559,Z559⟩,⟨(R u120 Z1193 120),Z4144,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1797,Z2424⟩,⟨⟨(R Z709 u143 143),Z3910,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1412,(R u70 Z1935 70),Z2607⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 (R Z2910 u119 119) 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z919,Z4003,Z919,Z919⟩,Z1561,(R u42 Z2227 42)⟩,⟨⟨Z459,Z3352,Z459,Z459⟩,⟨Z1043,Z4077,Z1043,Z1043⟩,(R Z1661 u161 161),Z2345⟩,⟨⟨(R Z601 u5 5),Z3644,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u122 Z1310 122),Z4166,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1831,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z749,Z3928,Z749,Z749⟩,Z1439,(R u7 Z1977 7),Z2650⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u122 Z3092 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z949,Z4022,Z949,Z949⟩,Z1581,Z2243⟩,⟨⟨Z501,Z3413,Z501,Z501⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4096,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1725,Z2383⟩,⟨⟨(R u6 Z638 6),Z3753,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1348 u59 59) u155 155),Z1852,Z2480⟩,⟨⟨Z784,(R Z3947 u26 26),Z784,Z784⟩,(R (R Z1480 u89 89) u125 125),Z2042,(R u120 Z2684 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2692 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z791,Z3953,Z791,Z791⟩,Z1490,(R u120 Z2051 120)⟩,⟨⟨(R u7 Z295 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z954,Z4027,Z954,Z954⟩,Z1586,Z2258⟩,⟨⟨Z510,Z3425,Z510,Z510⟩,⟨(R u70 Z1097 70),Z4103,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1744 u106 106),Z2388⟩,⟨⟨(R u6 Z648 6),Z3810,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1369 u89 89),Z1869,Z2486⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u54 Z2758 54),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z846,Z3974,Z846,Z846⟩,Z1519,(R (R (R u42 Z2138 42) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3262 u119 119) u123 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z982,Z4046,Z982,Z982⟩,Z1619,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z541,Z3501,Z541,Z541⟩,⟨(R u71 Z1144 71),Z4131,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1775,Z2411⟩,⟨⟨Z686,Z3899,Z686,Z686⟩,Z1395,(R Z1902 u69 69),(R u54 Z2554 54)⟩⟩,⟨⟨⟨Z141,(R Z2829 u56 56),Z141,Z141⟩,⟨Z896,Z3990,Z896,Z896⟩,Z1541,Z2214⟩,⟨⟨(R u65 Z399 65),Z3313,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1019,Z4064,Z1019,Z1019⟩,Z1637,Z2332⟩,⟨⟨Z569,Z3586,Z569,Z569⟩,⟨(R u120 Z1202 120),Z4150,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1805,Z2433⟩,⟨⟨(R u71 Z723 71),Z3915,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1420,(R u70 Z1949 70),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z928,Z4010,Z928,Z928⟩,Z1566,Z2232⟩,⟨⟨Z477,Z3375,Z477,Z477⟩,⟨(R Z1054 u69 69),Z4083,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,Z2358⟩,⟨⟨Z612,Z3663,Z612,Z612⟩,Z1322,Z1836,Z2467⟩,⟨⟨Z760,Z3935,Z760,Z760⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z1997 71),Z2661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u54 Z2703 54),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z800 1),Z3959,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1502 u26 26),(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u71 Z302 71),(R (R Z3208 u118 118) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z963,(R Z4032 u26 26),Z963,Z963⟩,Z1599,Z2268⟩,⟨⟨Z519,Z3445,Z519,Z519⟩,⟨(R u7 Z1113 7),Z4107,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1749,Z2393⟩,⟨⟨(R Z656 u142 142),Z3818,(R Z656 u142 142),(R Z656 u142 142)⟩,(R Z1373 u123 123),Z1879,(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u54 Z2762 54),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z870 u26 26),Z3978,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1528,(R (R (R u42 Z2143 42) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3294,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z989,(R Z4050 u26 26),Z989,Z989⟩,Z1623,Z2306⟩,⟨⟨(R Z552 u140 140),Z3522,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R Z1158 u119 119),Z4135,(R Z1158 u119 119),(R Z1158 u119 119)⟩,Z1783,Z2415⟩,⟨⟨(R u7 Z695 7),Z3903,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1404,(R u54 (R u6 Z1915 6) 54),(R u122 Z2582 122)⟩⟩,⟨⟨⟨Z164,(R u120 Z2903 120),Z164,Z164⟩,⟨Z902,Z3996,Z902,Z902⟩,Z1546,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u42 Z425 42),Z3320,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R Z1028 u5 5),Z4069,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1644 1),(R u42 Z2336 42)⟩,⟨⟨Z577,Z3611,Z577,Z577⟩,⟨(R u57 Z1229 57),Z4155,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1823 u164 164),Z2439⟩,⟨⟨(R u71 Z730 71),Z3921,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1426,(R u7 Z1965 7),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 (R u121 Z2977 121) 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z935,Z4014,Z935,Z935⟩,Z1571,(R u42 Z2236 42)⟩,⟨⟨Z484,Z3382,Z484,Z484⟩,⟨(R u6 Z1065 6),Z4088,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1701 42),Z2369⟩,⟨⟨Z619,Z3690,Z619,Z619⟩,Z1334,Z1842,Z2471⟩,⟨⟨Z769,Z3939,Z769,Z769⟩,Z1457,Z2011,(R u120 Z2674 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u54 Z2710 54),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z809 1),Z3964,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1509,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z973 u148 148),Z4036,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1611 u64 64) u160 160),(R Z2273 u106 106)⟩,⟨⟨Z527,Z3472,Z527,Z527⟩,⟨(R u7 Z1122 7),Z4112,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1758,Z2398⟩,⟨⟨(R u70 Z668 70),Z3825,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1381,Z1884,(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u54 Z2777 54) u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z3982,Z876,Z876⟩,Z1533,Z2185⟩,⟨⟨(R u1 Z373 1),(R u120 Z3299 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z995,(R Z4055 u26 26),Z995,Z995⟩,Z1627,(R Z2324 u105 105)⟩,⟨⟨Z556,Z3550,Z556,Z556⟩,⟨(R Z1186 u56 56),Z4140,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1794,Z2420⟩,⟨⟨(R u7 Z703 7),(R Z3907 u26 26),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1408,(R u6 Z1923 6),Z2594⟩⟩,⟨⟨⟨Z190,(R u120 (R (R Z2907 u118 118) u119 119) 120),Z190,Z190⟩,⟨Z909,Z4000,Z909,Z909⟩,Z1552,(R u42 Z2224 42)⟩,⟨⟨Z448,Z3327,Z448,Z448⟩,⟨Z1037,Z4074,Z1037,Z1037⟩,(R u1 Z1653 1),(R u42 Z2341 42)⟩,⟨⟨Z590,Z3635,Z590,Z590⟩,⟨(R u57 Z1235 57),Z4160,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1827,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z742,Z3925,Z742,Z742⟩,Z1430,(R u7 Z1973 7),(R (R (R Z2646 u113 113) u119 119) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3052,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z945,Z4018,Z945,Z945⟩,Z1576,Z2240⟩,⟨⟨Z495,Z3388,Z495,Z495⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4093,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1716,(R Z2380 u106 106)⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1345 u59 59) u155 155),Z1849,Z2475⟩,⟨⟨Z777,Z3944,Z777,Z777⟩,(R (R Z1477 u89 89) u125 125),(R Z2035 u56 56),(R u120 Z2679 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z2748 u113 113) u118 118) u119 119) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z824 65),Z3968,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,(R u42 Z2122 42)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3258 u119 119) u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z978,Z4041,Z978,Z978⟩,Z1615,Z2278⟩,⟨⟨Z532,Z3489,Z532,Z532⟩,⟨(R u7 Z1129 7),Z4126,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1769,Z2406⟩,⟨⟨(R u70 Z676 70),Z3895,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1385,Z1892,(R u54 Z2542 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2820,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z3986,Z886,Z886⟩,Z1537,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u1 Z382 1),Z3306,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1001,(R Z4060 u26 26),Z1001,Z1001⟩,Z1631,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z560,Z3559,Z560,Z560⟩,⟨Z1194,Z4145,Z1194,Z1194⟩,Z1798,Z2425⟩,⟨⟨(R u71 Z714 71),Z3911,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1413,(R u70 Z1938 70),Z2613⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 (R Z2911 u118 118) 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z921,Z4004,Z921,Z921⟩,Z1562,Z2228⟩,⟨⟨(R Z469 u106 106),Z3353,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1045,Z4078,Z1045,Z1045⟩,(R u65 Z1670 65),(R u42 Z2346 42)⟩,⟨⟨(R Z602 u5 5),Z3645,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1312,Z4167,Z1312,Z1312⟩,Z1832,Z2462⟩,⟨⟨Z751,Z3929,Z751,Z751⟩,Z1440,(R u7 Z1978 7),Z2651⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u122 Z3093 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z950,Z4023,Z950,Z950⟩,Z1582,Z2254⟩,⟨⟨Z503,Z3415,Z503,Z503⟩,⟨(R u70 Z1086 70),Z4097,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,Z2384⟩,⟨⟨(R u6 Z641 6),Z3754,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1353,Z1857,Z2482⟩,⟨⟨Z786,(R Z3948 u26 26),Z786,Z786⟩,Z1481,(R u120 Z2043 120),(R u120 Z2685 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2697,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z792,Z3954,Z792,Z792⟩,Z1491,(R u120 Z2054 120)⟩,⟨⟨(R u7 Z296 7),(R u122 Z3196 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z957,Z4029,Z957,Z957⟩,Z1587,Z2259⟩,⟨⟨Z512,Z3427,Z512,Z512⟩,⟨(R u70 Z1100 70),Z4104,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1745 u106 106),Z2389⟩,⟨⟨(R u6 Z650 6),Z3811,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1370 u89 89) u123 123),(R Z1874 u5 5),Z2487⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u54 Z2759 54),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z849,Z3975,Z849,Z849⟩,Z1520,(R (R (R u42 Z2140 42) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3263 u119 119) u123 123) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z983,Z4047,Z983,Z983⟩,Z1620,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R Z548 u140 140),Z3505,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨(R u71 Z1148 71),Z4132,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1777,Z2412⟩,⟨⟨(R u7 Z688 7),Z3900,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1396 u26 26),(R Z1903 u69 69),(R u54 Z2560 54)⟩⟩,⟨⟨⟨Z161,(R Z2830 u56 56),Z161,Z161⟩,⟨Z897,Z3991,Z897,Z897⟩,Z1543,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3317,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1022,Z4065,Z1022,Z1022⟩,Z1638,Z2333⟩,⟨⟨Z574,Z3598,Z574,Z574⟩,⟨(R u120 Z1204 120),Z4151,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1806,Z2434⟩,⟨⟨(R u71 Z726 71),Z3916,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1423,(R Z1952 u118 118),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 (R u121 Z2973 121) 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z929,Z4011,Z929,Z929⟩,Z1567,Z2233⟩,⟨⟨Z478,Z3376,Z478,Z478⟩,⟨Z1057,Z4084,Z1057,Z1057⟩,(R u42 Z1695 42),Z2359⟩,⟨⟨Z613,Z3665,Z613,Z613⟩,Z1327,Z1837,Z2468⟩,⟨⟨Z761,Z3936,Z761,Z761⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z1999 71),Z2662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u54 Z2704 54),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z804 1),Z3960,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1506 u26 26),(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u71 Z303 71),Z3211,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z965,Z4033,Z965,Z965⟩,Z1601,Z2269⟩,⟨⟨Z521,Z3446,Z521,Z521⟩,⟨(R u7 Z1116 7),Z4108,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1751,Z2394⟩,⟨⟨(R u70 Z661 70),Z3820,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1374 u89 89) u123 123),Z1880,(R u57 Z2497 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u54 Z2770 54),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3979,Z872,Z872⟩,Z1529,Z2170⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u120 Z3295 120),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z990,(R Z4051 u26 26),Z990,Z990⟩,Z1624,Z2311⟩,⟨⟨(R Z553 u140 140),Z3524,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1163,Z4137,Z1163,Z1163⟩,Z1784,Z2416⟩,⟨⟨(R u7 Z697 7),Z3904,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1405,(R u6 Z1918 6),Z2583⟩⟩,⟨⟨⟨Z187,(R u120 Z2904 120),Z187,Z187⟩,⟨Z903,Z3997,Z903,Z903⟩,Z1547,(R Z2221 u123 123)⟩,⟨⟨(R u42 Z428 42),Z3321,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨Z1032,Z4070,Z1032,Z1032⟩,(R u1 Z1647 1),Z2337⟩,⟨⟨Z578,Z3613,Z578,Z578⟩,⟨(R u57 Z1231 57),Z4156,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1824 u164 164),Z2444⟩,⟨⟨(R u71 Z732 71),Z3922,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1427,(R u7 Z1967 7),(R (R Z2643 u113 113) u119 119)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 (R u121 Z2979 121) 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z937,Z4015,Z937,Z937⟩,Z1572,(R u42 Z2237 42)⟩,⟨⟨Z486,Z3384,Z486,Z486⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4089,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u42 Z1704 42),Z2371⟩,⟨⟨Z622,Z3691,Z622,Z622⟩,Z1336,Z1846,Z2472⟩,⟨⟨Z771,Z3940,Z771,Z771⟩,Z1462,Z2016,Z2676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z811 1),Z3965,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1510,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z311 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z975 u148 148),Z4038,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1612 u64 64) u160 160),(R Z2275 u106 106)⟩,⟨⟨Z528,Z3473,Z528,Z528⟩,⟨(R u7 Z1124 7),Z4123,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1760,Z2399⟩,⟨⟨(R u70 Z670 70),Z3854,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1382,Z1886,(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2817,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,(R Z3983 u26 26),Z880,Z880⟩,Z1534,Z2188⟩,⟨⟨(R u1 Z376 1),Z3300,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z998,(R Z4056 u26 26),Z998,Z998⟩,Z1628,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z557,Z3553,Z557,Z557⟩,⟨(R Z1187 u56 56),Z4141,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1795,Z2421⟩,⟨⟨(R u7 Z704 7),(R Z3908 u26 26),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1409,(R u54 (R u6 Z1924 6) 54),Z2601⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 (R (R Z2908 u118 118) u119 119) 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z913,Z4001,Z913,Z913⟩,Z1553,(R u42 Z2225 42)⟩,⟨⟨Z450,Z3328,Z450,Z450⟩,⟨Z1039,Z4075,Z1039,Z1039⟩,(R u1 Z1655 1),(R u42 Z2342 42)⟩,⟨⟨Z596,Z3641,Z596,Z596⟩,⟨(R Z1237 u26 26),Z4161,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1828,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z745,Z3926,Z745,Z745⟩,Z1431,(R u7 Z1974 7),Z2647⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 Z3090 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z947,Z4019,Z947,Z947⟩,Z1578,Z2241⟩,⟨⟨Z496,Z3390,Z496,Z496⟩,⟨(R u6 Z1074 6),Z4094,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,(R Z2381 u106 106)⟩,⟨⟨Z633,Z3750,Z633,Z633⟩,(R (R Z1346 u59 59) u155 155),Z1850,Z2476⟩,⟨⟨Z778,Z3945,Z778,Z778⟩,(R Z1478 u125 125),Z2038,(R u120 Z2680 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z2750 u118 118) u119 119) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z830 65),Z3969,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R u42 Z2124 42)⟩,⟨⟨Z315,(R (R (R Z3259 u119 119) u123 123) u125 125),Z315,Z315⟩,⟨Z979,Z4042,Z979,Z979⟩,Z1616,Z2280⟩,⟨⟨Z534,Z3491,Z534,Z534⟩,⟨(R u7 Z1130 7),Z4127,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1772,Z2408⟩,⟨⟨(R u70 Z677 70),Z3896,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1392,Z1895,(R u54 Z2547 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3987,Z892,Z892⟩,Z1538,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u1 Z383 1),(R u120 Z3307 120),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1002,(R Z4061 u26 26),Z1002,Z1002⟩,Z1634,Z2329⟩,⟨⟨Z563,Z3560,Z563,Z563⟩,⟨(R u120 Z1196 120),Z4146,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1799,Z2427⟩,⟨⟨(R u71 Z717 71),Z3912,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,(R u70 Z1940 70),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u57 Z2926 57),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z924,Z4005,Z924,Z924⟩,Z1563,Z2229⟩,⟨⟨(R Z472 u106 106),Z3359,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1048,Z4080,Z1048,Z1048⟩,(R u65 Z1673 65),(R u42 Z2348 42)⟩,⟨⟨(R Z605 u5 5),Z3647,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u122 Z1314 122),Z1833,Z2463⟩,⟨⟨Z752,Z3930,Z752,Z752⟩,(R Z1449 u157 157),(R u71 Z1988 71),Z2655⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3103 u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z951,Z4024,Z951,Z951⟩,Z1583,Z2255⟩,⟨⟨Z504,Z3417,Z504,Z504⟩,⟨(R u70 Z1089 70),Z4099,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1741 u106 106),Z2385⟩,⟨⟨(R u6 Z642 6),Z3755,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1354,Z1860,Z2483⟩,⟨⟨Z787,Z3950,Z787,Z787⟩,Z1483,(R u120 Z2045 120),(R u120 Z2686 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2700,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z795 1),Z3955,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1496,Z2059⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u122 Z3197 122),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z958,Z4030,Z958,Z958⟩,Z1590,Z2266⟩,⟨⟨Z513,Z3441,Z513,Z513⟩,⟨(R Z1105 u118 118),Z4105,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1746,Z2390⟩,⟨⟨(R u6 Z651 6),Z3816,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1371 u89 89) u123 123),(R Z1875 u5 5),(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u54 Z2760 54),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z858,Z3976,Z858,Z858⟩,Z1522,(R (R (R u42 Z2141 42) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u120 Z3292 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z986,(R Z4048 u26 26),Z986,Z986⟩,Z1621,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R Z550 u140 140),Z3517,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u71 Z1150 71),Z4133,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1778,Z2413⟩,⟨⟨(R u7 Z691 7),Z3901,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1402,Z1905,(R (R Z2565 u58 58) u178 178)⟩⟩,⟨⟨⟨Z162,(R Z2831 u56 56),Z162,Z162⟩,⟨Z898,Z3992,Z898,Z898⟩,Z1544,(R Z2218 u105 105)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3318,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1025 u5 5),Z4067,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1639,(R u42 Z2334 42)⟩,⟨⟨Z575,Z3602,Z575,Z575⟩,⟨(R u120 Z1207 120),Z4152,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R Z1820 u164 164),Z2435⟩,⟨⟨(R u71 Z727 71),Z3919,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1424,Z1958,Z2630⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 (R u121 Z2974 121) 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z931,Z4012,Z931,Z931⟩,Z1569,(R u42 Z2234 42)⟩,⟨⟨Z480,Z3378,Z480,Z480⟩,⟨(R u6 Z1060 6),Z4085,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1696,Z2363⟩,⟨⟨Z616,Z3670,Z616,Z616⟩,Z1328,Z1839,Z2469⟩,⟨⟨Z763,Z3937,Z763,Z763⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z2002 71),Z2663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u54 Z2706 54),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z806 1),Z3962,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1507 u26 26),(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u71 Z308 71),Z3231,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z970,Z4034,Z970,Z970⟩,(R (R Z1609 u64 64) u160 160),(R Z2270 u106 106)⟩,⟨⟨Z522,Z3469,Z522,Z522⟩,⟨(R u7 Z1118 7),Z4110,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1752,Z2395⟩,⟨⟨(R u70 Z664 70),Z3823,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,Z1881,(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u54 Z2771 54),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3980,Z873,Z873⟩,Z1530,Z2181⟩,⟨⟨Z368,Z3296,Z368,Z368⟩,⟨Z992,(R Z4053 u26 26),Z992,Z992⟩,Z1625,Z2317⟩,⟨⟨Z554,Z3545,Z554,Z554⟩,⟨Z1168,Z4138,Z1168,Z1168⟩,Z1786,Z2418⟩,⟨⟨(R u7 Z700 7),Z3905,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1406,(R u6 Z1920 6),(R u122 Z2587 122)⟩⟩,⟨⟨⟨Z188,(R u120 Z2905 120),Z188,Z188⟩,⟨Z905,Z3998,Z905,Z905⟩,Z1549,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u42 Z434 42),Z3323,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1034,Z4071,Z1034,Z1034⟩,(R u1 Z1649 1),Z2339⟩,⟨⟨Z579,Z3632,Z579,Z579⟩,⟨(R u57 Z1232 57),Z4157,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1825 u164 164),Z2450⟩,⟨⟨Z735,Z3923,Z735,Z735⟩,Z1428,(R u7 Z1968 7),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 (R u121 Z2981 121) 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z939,(R Z4016 u26 26),Z939,Z939⟩,Z1573,(R u42 Z2238 42)⟩,⟨⟨Z490,Z3385,Z490,Z490⟩,⟨(R u6 Z1069 6),Z4090,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u42 Z1707 42),(R Z2376 u106 106)⟩,⟨⟨Z625,Z3696,Z625,Z625⟩,Z1339,Z1847,Z2473⟩,⟨⟨Z772,Z3941,Z772,Z772⟩,Z1468,Z2022,Z2677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2726 u61 61) u181 181),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z814 u145 145),Z3966,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1511,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z976 u148 148),Z4039,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2276⟩,⟨⟨Z529,Z3475,Z529,Z529⟩,⟨(R u7 Z1126 7),Z4124,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1763,Z2401⟩,⟨⟨(R u70 Z673 70),Z3866,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1383,Z1889,(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,(R Z3984 u26 26),Z882,Z882⟩,Z1535,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),(R u120 Z3304 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z999,(R Z4057 u26 26),Z999,Z999⟩,Z1629,(R Z2326 u125 125)⟩,⟨⟨Z558,Z3555,Z558,Z558⟩,⟨Z1191,Z4142,Z1191,Z1191⟩,Z1796,Z2422⟩,⟨⟨(R u7 Z706 7),Z3909,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1410,(R u54 (R u6 Z1925 6) 54),Z2606⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 (R (R Z2909 u118 118) u119 119) 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z916,Z4002,Z916,Z916⟩,Z1555,(R u42 Z2226 42)⟩,⟨⟨Z453,Z3351,Z453,Z453⟩,⟨Z1041,Z4076,Z1041,Z1041⟩,(R u1 Z1658 1),Z2343⟩,⟨⟨Z599,Z3642,Z599,Z599⟩,⟨(R u122 Z1308 122),Z4165,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1830,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z746,Z3927,Z746,Z746⟩,Z1434,(R u7 Z1976 7),Z2649⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z3091 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z948,Z4020,Z948,Z948⟩,Z1579,Z2242⟩,⟨⟨Z500,Z3412,Z500,Z500⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4095,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1722,Z2382⟩,⟨⟨(R u6 Z635 6),Z3752,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1347 u59 59) u155 155),Z1851,Z2479⟩,⟨⟨Z781,Z3946,Z781,Z781⟩,(R (R Z1479 u89 89) u125 125),(R u120 Z2040 120),Z2683⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z2751 u113 113) u118 118) u125 125),Z35,Z35⟩,⟨(R (R Z840 u89 89) u113 113),Z3970,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1517,(R u42 Z2126 42)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z980,Z4043,Z980,Z980⟩,Z1617,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z538,Z3495,Z538,Z538⟩,⟨(R u71 Z1139 71),Z4129,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1773,Z2409⟩,⟨⟨(R u70 Z679 70),Z3897,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1393,(R Z1900 u69 69),(R u54 Z2548 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3988,Z894,Z894⟩,Z1539,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u1 Z385 1),(R u120 Z3308 120),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1003,(R Z4062 u26 26),Z1003,Z1003⟩,Z1635,(R u42 Z2330 42)⟩,⟨⟨Z564,Z3581,Z564,Z564⟩,⟨(R u120 Z1198 120),Z4147,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1800,Z2430⟩,⟨⟨(R u71 Z720 71),Z3913,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,(R u70 Z1944 70),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2927 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z925,Z4006,Z925,Z925⟩,Z1564,Z2230⟩,⟨⟨(R Z473 u106 106),Z3372,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R Z1051 u69 69),Z4081,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),Z2353⟩,⟨⟨Z609,Z3651,Z609,Z609⟩,(R u122 Z1315 122),Z1834,Z2464⟩,⟨⟨Z755,Z3933,Z755,Z755⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z1991 71),Z2656⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3158,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z952,Z4025,Z952,Z952⟩,Z1584,Z2256⟩,⟨⟨Z506,Z3422,Z506,Z506⟩,⟨(R u70 Z1091 70),Z4100,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1742,Z2386⟩,⟨⟨(R u6 Z644 6),Z3756,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1356,Z1863,Z2484⟩,⟨⟨Z789,Z3951,Z789,Z789⟩,Z1484,Z2048,Z2689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457780 ok2457780)
