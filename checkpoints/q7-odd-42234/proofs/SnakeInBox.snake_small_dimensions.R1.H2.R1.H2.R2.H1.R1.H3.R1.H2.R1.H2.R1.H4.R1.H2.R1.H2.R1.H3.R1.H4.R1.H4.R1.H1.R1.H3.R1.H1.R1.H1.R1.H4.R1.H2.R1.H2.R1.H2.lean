import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16712007864) (lf 155653) (lf 155653)) (node (lf 30239321546787) (lf 12885426181) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311925) (lf 122610379350219)) (node (node (lf 1302663) (lf 3178765) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 12886089792) (lf 102816082649251) (lf 102816082649251)) (lf 9371806279240076607646) (lf 6778806307)) (node (node (lf 1677910037) (lf 3506485) (lf 1677910037) (lf 1677910037)) (node (lf 132503030833321) (lf 136351656640566) (lf 132503030833321) (lf 132503030833321)) (lf 8486466157489704943750) (lf 16175145189)) (node (node (lf 6375596055) (lf 3457383) (lf 6375596055) (lf 6375596055)) (lf 35737953443865) (lf 16040714439) (lf 61030076833871))) (node (node (node (lf 1089541) (lf 14020102025499227553884) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 16912449541) (lf 127005875314855) (lf 127005875314855)) (lf 106115557138589) (lf 8389369885)) (node (node (lf 1812111379) (lf 3227925) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 17046839422) (lf 7315234853) (lf 7315234853)) (lf 106115557171377) (lf 13134550210374361710628)) (node (node (lf 1269787) (lf 3244351) (lf 1269787) (lf 1269787)) (node (lf 92484965266054652776169490) (lf 126456722931776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 58829979639883) (lf 59930564976683)) (node (node (lf 35736342732825) (lf 3342703) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184565) (lf 5839151171) (lf 140203773485287))) (node (node (node (lf 1630343) (lf 14093889002893577273406) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 12483354682) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356211743) (lf 69825364418591)) (node (node (lf 1946361877) (lf 3277089) (lf 1946361877) (lf 1946361877)) (node (lf 3288719399) (lf 100066832859176) (lf 3288719399) (lf 3288719399)) (lf 5570650179) (lf 61029808136231)) (node (node (lf 981871590655615122) (lf 3162443) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1499191) (lf 128657491050586) (lf 1499191) (lf 1499191)) (lf 1053962173398221003) (lf 129758144315562)) (node (node (lf 6644080675) (lf 3187075) (lf 6644080675) (lf 6644080675)) (lf 34638710399003) (lf 6376054855) (lf 132507192074417))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 16644104312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691372703) (lf 140202699579599)) (node (node (lf 84022336846697872777953286) (lf 3244331) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 119858847760436) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 66527500755045)) (node (node (lf 14832345243) (lf 3440987) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558581) (lf 16108044394) (lf 35737953558581) (lf 35737953558581)) (lf 8707854109071898132676) (lf 130307900350669)) (node (node (lf 55528894341157) (lf 3211649) (lf 55528894341157) (lf 55528894341157)) (lf 104466222637210) (lf 8120885273) (lf 811059)))) (node (node (node (node (lf 548899) (lf 8389615675) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 14630469637) (lf 56628540153895) (lf 56628540153895)) (lf 68723570810909) (lf 122060556427466)) (node (node (lf 1695903) (lf 3293453) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 14630920282) (lf 837765199746654370) (lf 837765199746654370)) (lf 70922862583857) (lf 7181459523)) (node (node (lf 84626873552489231146975240) (lf 3424567) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8855234388183685070992) (lf 117660227125306) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15638077639) (lf 15638241449)) (node (node (lf 10805829783) (lf 3359083) (lf 10805829783) (lf 10805829783)) (lf 106115288719541) (lf 1712335) (lf 69826438291535))) (node (node (node (lf 565253) (lf 14020102025498287898684) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 139271) (lf 127005875364007) (lf 127005875364007)) (lf 139100905971885) (lf 139103053766861)) (node (node (lf 5570224147) (lf 3277079) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 102264782405656) (lf 11611234469) (lf 11611234469)) (lf 7121298999747529801888) (lf 15638241477)) (node (node (lf 10404224882845128286226) (lf 3375425) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638464533) (lf 138551351017536) (lf 31339638464533) (lf 31339638464533)) (lf 12175328519692063703115) (lf 109412288176133265261609034)) (node (node (lf 106113677910169) (lf 3424627) (lf 106113677910169) (lf 106113677910169)) (lf 106115288604825) (lf 680005) (lf 140203773485231))) (node (node (node (lf 6198790635083801870468) (lf 17114710238) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 14362402902) (lf 97318121824421) (lf 97318121824421)) (lf 69823216705591) (lf 17114587355)) (node (node (lf 86321931657363) (lf 3260709) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 119858042454056) (lf 4228243499) (lf 4228243499)) (lf 13624713411) (lf 13208364209916567142438)) (node (node (lf 4093878299) (lf 3342667) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835947558) (lf 139652607492186) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315497029) (lf 59930565189709)) (node (node (lf 6644129827) (lf 3416479) (lf 6644129827) (lf 6644129827)) (lf 34638576050203) (lf 52232641470487) (lf 132507057660081))) (node (node (node (lf 918828892453732484) (lf 3260675) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 17046757502) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309487) (lf 14967087265)) (node (node (lf 118207768879251) (lf 3178801) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 16107601972) (lf 1450033) (lf 1450033)) (lf 12027664488512300269574) (lf 1621361843598311524)) (node (node (lf 12684861589) (lf 3211615) (lf 12684861589) (lf 12684861589)) (node (lf 35737953558569) (lf 16644964472) (lf 35737953558569) (lf 35737953558569)) (lf 7449731147) (lf 139104396091621)) (node (node (lf 99517145063587) (lf 1089553) (lf 99517145063587) (lf 99517145063587)) (lf 1548349) (lf 52233044189259) (lf 2040037)))) (node (node (node (node (lf 1597573) (lf 8255266907) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 15435874309) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557187757) (lf 122060489179290)) (node (node (lf 270353) (lf 3244303) (lf 270353) (lf 270353)) (node (lf 3288703019) (lf 15436226662) (lf 3288703019) (lf 3288703019)) (lf 96718788228421268288241696) (lf 59930162520133)) (node (node (lf 101715094446217) (lf 3359035) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959857203) (lf 128655343566906) (lf 3959857203) (lf 3959857203)) (lf 127557309087940) (lf 16712016041)) (node (node (lf 12819095707) (lf 3506539) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 16174948557) (lf 140203907735787))) (node (node (node (lf 1613957) (lf 139104127525053) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 10201653272) (lf 1384489) (lf 1384489)) (lf 9298023808194401632412) (lf 1135028616763637916)) (node (node (lf 10134659219) (lf 3195163) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 125354526933016) (lf 12685025453) (lf 12685025453)) (lf 869299194036617376) (lf 15906676901)) (node (node (lf 102814874558611) (lf 3547567) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464594523139899412) (lf 126458199326806) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206375243971) (lf 109412288167125515646877738)) (node (node (lf 10805813401) (lf 3252619) (lf 10805813401) (lf 10805813401)) (lf 7084382990303170461848) (lf 5570600981) (lf 9372026984762366017710))) (node (node (node (lf 368669) (lf 140203706269886) (lf 368669) (lf 368669)) (node (lf 101716168335497) (lf 15301927012) (lf 101716168335497) (lf 101716168335497)) (lf 69823216672799) (lf 14967038111)) (node (node (lf 810733704834072708) (lf 3309863) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7449600047) (lf 16107503656) (lf 7449600047) (lf 7449600047)) (lf 6778560579) (lf 131407143297191)) (node (node (lf 6241394717) (lf 3490133) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579116744491030) (lf 136354743648356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832738507) (lf 68726792429645)) (node (node (lf 93469629776035) (lf 3539325) (lf 93469629776035) (lf 93469629776035)) (lf 94905178115550791936065562) (lf 122609976533143) (lf 8892402629997261095088))) (node (node (node (lf 253959) (lf 3449251) (lf 253959) (lf 253959)) (node (lf 58827831861283) (lf 11275477032) (lf 58827831861283) (lf 58827831861283)) (lf 140200551866527) (lf 122060556337312)) (node (node (lf 100615985488019) (lf 3162419) (lf 100615985488019) (lf 100615985488019)) (node (lf 11215908654132681342992) (lf 102266795671606) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15503777987) (lf 15638257893)) (node (node (lf 2214846491) (lf 3375461) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136297) (lf 139654620758136) (lf 66524279136297) (lf 66524279136297)) (lf 14027448523) (lf 139104396091565)) (node (node (lf 99517413531813) (lf 11274616837) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311931) (lf 52232909905995) (lf 1876149)))) (node (node (node (node (lf 1335443) (lf 70926889607277) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 1966085) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665309) (lf 6241869853)) (node (node (lf 1450129) (lf 3490067) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 16643981329) (lf 3288703013) (lf 3288703013)) (lf 106115691421857) (lf 59930430971941)) (node (node (lf 828750302635278484) (lf 3522875) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3691405347) (lf 139650460008506) (lf 3691405347) (lf 3691405347)) (lf 127557309087880) (lf 61030211084363)) (node (node (lf 14966841503) (lf 3342701) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 745555) (lf 132507192058063))) (node (node (node (lf 581639) (lf 70927023595583) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 12080701492) (lf 26940786663433) (lf 26940786663433)) (lf 35738356244535) (lf 52232909938719)) (node (node (lf 1220629) (lf 3522845) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 136349643374616) (lf 15906349229) (lf 15906349229)) (lf 5033730115) (lf 61029942616163)) (node (node (lf 120407194820755) (lf 3195205) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (lf 129207314800843) (lf 131407411765419)) (node (node (lf 1335331) (lf 3449251) (lf 1335331) (lf 1335331)) (lf 9150449853405433495704) (lf 6241689621) (lf 9372022478413690945710))) (node (node (node (lf 1286289) (lf 70927023808577) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 15704580202) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405487) (lf 140202699612375)) (node (node (lf 47830836387863) (lf 3457321) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 100067638165556) (lf 16040468655) (lf 16040468655)) (lf 15369543875) (lf 127558852591782)) (node (node (lf 85837127663781805736280084) (lf 3490135) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101167352037526) (lf 16108011622) (lf 101167352037526) (lf 101167352037526)) (lf 15906513101) (lf 132507057873125)) (node (node (lf 55528894275619) (lf 3441023) (lf 55528894275619) (lf 55528894275619)) (lf 103916399583387) (lf 122060220711062) (lf 1007715))) (node (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 12215001142) (lf 129204361732267) (lf 129204361732267)) (lf 9371810785588751548590) (lf 14765654176)) (node (node (lf 6715326495144419672198) (lf 3375413) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751783081) (lf 125356540198966) (lf 106114751783081) (lf 106114751783081)) (lf 118211393151171) (lf 132506789404841)) (node (node (lf 2080595991) (lf 3539301) (lf 2080595991) (lf 2080595991)) (lf 66524816023605) (lf 13893198023) (lf 9298226494919463764140)) (node (node (lf 8412526037914533249156) (lf 12214255621) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570860077) (lf 104576584825608357357961242) (lf 8658034745))))) (node (node (node (node (node (lf 548869) (lf 8523849851) (lf 548869) (lf 548869)) (node (lf 56627600613411) (lf 12885991488) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311917) (lf 122610379350171)) (node (node (lf 1433735) (lf 3195149) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 14362001425) (lf 129204361715875) (lf 129204361715875)) (lf 1581121) (lf 7181492323)) (node (node (lf 2214797335) (lf 3522869) (lf 2214797335) (lf 2214797335)) (node (lf 132504104607917) (lf 138550679928886) (lf 132504104607917) (lf 132504104607917)) (lf 14027382981) (lf 132506789388457)) (node (node (lf 6375858207) (lf 3539303) (lf 6375858207) (lf 6375858207)) (lf 66524816023593) (lf 16040845519) (lf 61030076833839))) (node (node (node (lf 73733) (lf 14020102025499227553852) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 16912523388) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472885) (lf 14832853197)) (node (node (lf 3422724115) (lf 3162391) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 92369177608216) (lf 7315365933) (lf 7315365933)) (lf 106115557171361) (lf 13134568224772871192612)) (node (node (lf 50031738724379) (lf 3277119) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 128655746220096) (lf 1482805) (lf 1482805)) (lf 58829979607107) (lf 61030076801099)) (node (node (lf 10625473221738958618640) (lf 3482023) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 101716973658265) (lf 5839151123) (lf 131407411994831))) (node (node (node (lf 9739988966106397196292) (lf 14093889002892771967038) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 89464347826474012186542088) (lf 12885426183) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823350956087) (lf 12913148743045081579550)) (node (node (lf 3556974613) (lf 3178789) (lf 3556974613) (lf 3556974613)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 6644392003) (lf 13208364209916567371846)) (node (node (lf 1286173) (lf 3195211) (lf 1286173) (lf 1286173)) (node (lf 34638441930791) (lf 16107913306) (lf 34638441930791) (lf 34638441930791)) (lf 5167996997) (lf 130857655943338)) (node (node (lf 2886000675) (lf 3219847) (lf 2886000675) (lf 2886000675)) (lf 33539064487979) (lf 6376054807) (lf 132507191877809))) (node (node (node (lf 1417373) (lf 3195139) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 16912449543) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117047) (lf 140202699579551)) (node (node (lf 84023517438318590189256710) (lf 3260715) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (lf 56630151012419) (lf 57731273498665)) (node (node (lf 10805813397) (lf 3473755) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813353) (lf 136355146301546) (lf 31339772813353) (lf 31339772813353)) (lf 1695823) (lf 130307900350637)) (node (node (lf 88253503491431971867082756) (lf 1089543) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855787295844155546) (lf 991257) (lf 679987)))) (node (node (node (node (lf 9518817198302440767492) (lf 8523833451) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724199971) (lf 14630821978) (lf 30239724199971) (lf 30239724199971)) (lf 95507501207548606221221916) (lf 999920078253801626)) (node (node (lf 1695919) (lf 3326221) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738221944865) (lf 7181459491)) (node (node (lf 88520954929301) (lf 3473719) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497320592) (lf 119859250413626) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027382921) (lf 16712081641)) (node (node (lf 12819112095) (lf 3391851) (lf 12819112095) (lf 12819112095)) (lf 101717107974313) (lf 16174948559) (lf 69826438291503))) (node (node (node (lf 1122437) (lf 16980484317) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 1105937) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084401006900703232156) (lf 139103053766813)) (node (node (lf 3422773267) (lf 3375385) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 105563317338136) (lf 12684992683) (lf 12684992683)) (lf 869299194305118384) (lf 15638241445)) (node (node (lf 10404368998033204142098) (lf 3408193) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 139650862661696) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416455883) (lf 109412288176133265261609002)) (node (node (lf 10805829785) (lf 3473779) (lf 10805829785) (lf 10805829785)) (lf 136902151184553) (lf 679957) (lf 140203773452495))) (node (node (node (lf 237585) (lf 17114710206) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 14630469639) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705583) (lf 14967070879)) (node (node (lf 99516071190675) (lf 3162407) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 125355600674856) (lf 7449468971) (lf 7449468971)) (lf 13624729795) (lf 13208364209366475784230)) (node (node (lf 6241361947) (lf 3375445) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835947542) (lf 126459138850916) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315628109) (lf 59930565189677)) (node (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (lf 94905178124558541550665770) (lf 47834326425623) (lf 132506789224625))) (node (node (node (lf 253969) (lf 3326211) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 10200743953) (lf 1400875) (lf 1400875)) (lf 105015911309471) (lf 14966988961)) (node (node (lf 100615985504407) (lf 3211569) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416622121) (lf 136351522422836) (lf 35737416622121) (lf 35737416622121)) (lf 12027736546106338197510) (lf 1621361843598295080)) (node (node (lf 14832345237) (lf 3318163) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558553) (lf 16913399932) (lf 35737953558553) (lf 35737953558553)) (lf 6375989319) (lf 132507057823949)) (node (node (lf 125905424130211) (lf 1187973) (lf 125905424130211) (lf 125905424130211)) (lf 35738222026805) (lf 52233044189211) (lf 2039989)))) (node (node (node (node (lf 1204359) (lf 8255266875) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 15436128358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557187741) (lf 1810525)) (node (node (lf 401425) (lf 3260687) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 15704342545) (lf 3020251173) (lf 3020251173)) (lf 96718788228421268019740704) (lf 59930162520101)) (node (node (lf 101715631349897) (lf 3391803) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187619) (lf 16107651130) (lf 3557187619) (lf 3557187619)) (lf 114362498449544) (lf 9150666052579048063144)) (node (node (lf 14966579355) (lf 3178861) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 16174948557) (lf 132507192090831))) (node (node (node (lf 73735) (lf 139104060407996) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 11274616839) (lf 26940786663461) (lf 26940786663461)) (lf 9298010295745849426076) (lf 1826911)) (node (node (lf 10403094675) (lf 3244315) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 126454038577176) (lf 15906250925) (lf 15906250925)) (lf 869298094524989600) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 3391811) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608667668) (lf 128657222615126) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314784459) (lf 109412288176132714901618730)) (node (node (lf 12953329821) (lf 3375481) (lf 12953329821) (lf 12953329821)) (lf 9150449853405433594024) (lf 761925) (lf 8855513644349823500462))) (node (node (node (lf 630813) (lf 140203706269886) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 15435874311) (lf 128104447402121) (lf 128104447402121)) (lf 96111964126363120197550110) (lf 17114587343)) (node (node (lf 1237015) (lf 3375401) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 136350717116456) (lf 11879702699) (lf 11879702699)) (lf 6778626117) (lf 130857454854342)) (node (node (lf 4093878293) (lf 3408215) (lf 4093878293) (lf 4093878293)) (node (lf 105015642742935) (lf 138553766936676) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 68726792429613)) (node (node (lf 1351717) (lf 3359103) (lf 1351717) (lf 1351717)) (lf 94905178124557991190806554) (lf 14899929286) (lf 1085498367919390896))) (node (node (node (lf 385031) (lf 3482023) (lf 385031) (lf 385031)) (node (lf 10994520702001000833058) (lf 12080021521) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551833775) (lf 14899970208)) (node (node (lf 118208171532435) (lf 3195187) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526761) (lf 105565330604086) (lf 97318524526761) (lf 97318524526761)) (lf 14430101703) (lf 128108608659625)) (node (node (lf 2214846487) (lf 3391845) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136281) (lf 139654889193596) (lf 66524279136281) (lf 66524279136281)) (lf 14027448519) (lf 9298240007368016167116)) (node (node (lf 125905692598437) (lf 11275378728) (lf 125905692598437) (lf 125905692598437)) (lf 33539064504365) (lf 52232909905947) (lf 138555109966004)))) (node (node (node (node (lf 1597587) (lf 70926889492573) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 1966213) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021037) (lf 68725718605901)) (node (node (lf 1712273) (lf 3522835) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 16644186232) (lf 4094042157) (lf 4094042157)) (lf 106115691389105) (lf 59930162274341)) (node (node (lf 828746454143238280) (lf 3178813) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3691405331) (lf 117660629778496) (lf 3691405331) (lf 3691405331)) (lf 127557309071496) (lf 61030211084331)) (node (node (lf 8191210140627843104918) (lf 3211631) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 680003) (lf 132507192058031))) (node (node (node (lf 1122439) (lf 69826438225983) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 12214255623) (lf 57727649128487) (lf 57727649128487)) (lf 35738356244511) (lf 69825364451407)) (node (node (lf 29138736029715) (lf 3522847) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 138548666662936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5033746499) (lf 57731273482279)) (node (node (lf 120409073901723) (lf 3342661) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058213) (lf 139652339056726) (lf 12685058213) (lf 12685058213)) (lf 129207314768067) (lf 130857723322570)) (node (node (lf 2617548835) (lf 3473785) (lf 2617548835) (lf 2617548835)) (lf 9150449853405299277976) (lf 1531274456344330260) (lf 132507192107241))) (node (node (node (lf 1417361) (lf 70926889590849) (lf 1417361) (lf 1417361)) (node (lf 101716705222793) (lf 1966087) (lf 101716705222793) (lf 101716705222793)) (lf 106115691405471) (lf 122610245099679)) (node (node (lf 47832447000599) (lf 3522857) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 102266661453876) (lf 11745452199) (lf 11745452199)) (lf 125907840311491) (lf 1071984270166769830)) (node (node (lf 10805813403) (lf 3227993) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552431766) (lf 136354877866086) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 139104396091627)) (node (node (lf 29140078370853) (lf 3473791) (lf 29140078370853) (lf 29140078370853)) (lf 105015911211163) (lf 122060220711062) (lf 1007699))) (node (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 12482723857) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751548574) (lf 6913040483)) (node (node (lf 7895918115861830975622) (lf 3391797) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 126456051843126) (lf 132503030849705) (lf 132503030849705)) (lf 127007486173379) (lf 16712016103)) (node (node (lf 4228112411) (lf 3359079) (lf 4228112411) (lf 4228112411)) (lf 31339638497305) (lf 14966972619) (lf 9298240007367613317292)) (node (node (lf 8412526040113556504708) (lf 12214902838) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723570860061) (lf 104576584825608357357895706) (lf 8121032761))))) (node (node (node (node (node (lf 286739) (lf 8389615723) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 14362001413) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311901) (lf 121510733373595)) (node (node (lf 1695879) (lf 3244301) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 14362484822) (lf 129205167055019) (lf 129205167055019)) (lf 35738356260913) (lf 6913024067)) (node (node (lf 2214797333) (lf 3359031) (lf 2214797333) (lf 2214797333)) (node (lf 132504104607913) (lf 139650191573046) (lf 132504104607913) (lf 132504104607913)) (lf 15637995717) (lf 16712016101)) (node (node (lf 86441664369572614550798358) (lf 3228009) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524816023577) (lf 8781650092566125297862) (lf 69826438324303))) (node (node (node (lf 172037) (lf 14020102025499227422780) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 17046683653) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472877) (lf 16980353243)) (node (node (lf 1812127763) (lf 3211543) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238059478307651620) (lf 98966247473176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 106115557105825) (lf 13134568226422339960868)) (node (node (lf 50031738740763) (lf 3309887) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834773) (lf 16107700288) (lf 33538661834773) (lf 33538661834773)) (lf 12175256455500821782594) (lf 61030076801067)) (node (node (lf 10625612834976808796176) (lf 3359091) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 136901614280873) (lf 6107586627) (lf 131407411994799))) (node (node (node (lf 9740061023700435124228) (lf 14093884496544365527102) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 89464347826477860678582280) (lf 12886007872) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823350956079) (lf 14967070935)) (node (node (lf 3557007381) (lf 3195173) (lf 3557007381) (lf 3557007381)) (node (lf 7449485359) (lf 105564391079976) (lf 7449485359) (lf 7449485359)) (lf 97322144410151951708749891) (lf 13208364209916567371814)) (node (node (lf 2214830107) (lf 3244363) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680279) (lf 136354072559706) (lf 34638307680279) (lf 34638307680279)) (lf 7315497035) (lf 1941613)) (node (node (lf 3422871587) (lf 3375485) (lf 3422871587) (lf 3422871587)) (lf 34638576115755) (lf 5839052823) (lf 132507057856721))) (node (node (node (lf 1679517) (lf 3219847) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 16912539772) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117039) (lf 9371950412022486253726)) (node (node (lf 87421443301523) (lf 3309867) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 126455917625396) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 66527500754985)) (node (node (lf 12684894365) (lf 3490139) (lf 12684894365) (lf 12684894365)) (node (lf 31339772813337) (lf 138554169589866) (lf 31339772813337) (lf 31339772813337)) (lf 5302214727) (lf 139104127639757)) (node (node (lf 88255274378863047984037892) (lf 1106053) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103366643761306) (lf 189124053745688) (lf 1666398938913718322)))) (node (node (node (node (lf 1204357) (lf 8523833435) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 15301640197) (lf 56628540137507) (lf 56628540137507)) (lf 95509714830349899919622172) (lf 122060556427418)) (node (node (lf 927837191354318982) (lf 3162383) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 15302008932) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 96716463925156082222497824) (lf 1876069)) (node (node (lf 101715631349911) (lf 3506487) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827497287824) (lf 125356808634426) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15638077637) (lf 136905372803241)) (node (node (lf 14966595743) (lf 3441003) (lf 14966595743) (lf 14966595743)) (lf 101717107974297) (lf 16174948559) (lf 13503516619794991923246))) (node (node (node (lf 1220741) (lf 16980484285) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 1187975) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401697964) (lf 16980353229)) (node (node (lf 5570256915) (lf 3490073) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 117657945423896) (lf 15906218155) (lf 15906218155)) (lf 869299194305118368) (lf 128108474179749)) (node (node (lf 102815008792731) (lf 3440961) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782356) (lf 119861129461846) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509478091) (lf 109411845445267746617638954)) (node (node (lf 12953329823) (lf 3506547) (lf 12953329823) (lf 12953329823)) (lf 136902151184537) (lf 6241804357) (lf 140203773452463))) (node (node (node (lf 368657) (lf 17114579134) (lf 368657) (lf 368657)) (node (lf 101716705222823) (lf 14630838362) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705567) (lf 14967038159)) (node (node (lf 99516339658901) (lf 3211559) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 126455112319016) (lf 4228243495) (lf 4228243495)) (lf 111063963566275) (lf 131407277777063)) (node (node (lf 2214830101) (lf 3391829) (lf 2214830101) (lf 2214830101)) (node (lf 11437233557518980268054) (lf 128658162139236) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027432139) (lf 68726792478797)) (node (node (lf 11476967587) (lf 3473789) (lf 11476967587) (lf 11476967587)) (lf 94905178124558541550665754) (lf 52232641372183) (lf 1085498367919587536))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 10201735192) (lf 58827831877675) (lf 58827831877675)) (lf 140200551866551) (lf 14832771233)) (node (node (lf 118208171548823) (lf 3260721) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416605737) (lf 138550545711156) (lf 35737416605737) (lf 35737416605737)) (lf 13893165251) (lf 132506789404901)) (node (node (lf 14832607389) (lf 3342687) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023607) (lf 17047617662) (lf 66524816023607) (lf 66524816023607)) (lf 7449731143) (lf 132507057823917)) (node (node (lf 99517413499043) (lf 10200743941) (lf 99517413499043) (lf 99517413499043)) (lf 35738222026797) (lf 51133398278171) (lf 2072805)))) (node (node (node (node (lf 1335431) (lf 8255135803) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 15704342533) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139101174472891) (lf 6241869901)) (node (node (lf 1187977) (lf 3293455) (lf 1187977) (lf 1187977)) (node (lf 4094009387) (lf 1966097) (lf 4094009387) (lf 4094009387)) (lf 96718788228420168508112928) (lf 55531981545509)) (node (node (lf 6789122479188201341064) (lf 3440955) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 136351925076026) (lf 3557187603) (lf 3557187603)) (lf 1044949476048404616) (lf 1925227)) (node (node (lf 12819095703) (lf 3195245) (lf 12819095703) (lf 12819095703)) (lf 136902151184567) (lf 1974481) (lf 132507192090799))) (node (node (node (lf 188423) (lf 2089087) (lf 188423) (lf 188423)) (node (lf 31338833174565) (lf 11275395112) (lf 31338833174565) (lf 31338833174565)) (lf 9298023808193998979228) (lf 52232909938767)) (node (node (lf 10403111059) (lf 3277083) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 128653061865496) (lf 12684992677) (lf 12684992677)) (lf 1597507) (lf 1062977070777794724)) (node (node (lf 120409073885339) (lf 3424579) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685090997) (lf 16107880534) (lf 12685090997) (lf 12685090997)) (lf 120410416439491) (lf 131407546245323)) (node (node (lf 12953329817) (lf 3408249) (lf 12953329817) (lf 12953329817)) (lf 9150449853405433594008) (lf 761877) (lf 9372026984762365821102))) (node (node (node (lf 630829) (lf 70927023841401) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 15436144742) (lf 128104984289445) (lf 128104984289445)) (lf 96114251527134608856825886) (lf 17114587295)) (node (node (lf 30238247673875) (lf 3408169) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 138549740404776) (lf 11879702695) (lf 11879702695)) (lf 11953940561512599404548) (lf 130857454854310)) (node (node (lf 6241361941) (lf 3424599) (lf 6241361941) (lf 6241361941)) (node (lf 104465954168998) (lf 139653278580836) (lf 104465954168998) (lf 104465954168998)) (lf 14027432133) (lf 13429720636300764741676)) (node (node (lf 29139809902627) (lf 3383707) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559979) (lf 14899929238) (lf 1085498367650955440))) (node (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 12080783412) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551833759) (lf 122060556337312)) (node (node (lf 118209782145171) (lf 3227955) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783085) (lf 117659958689846) (lf 106114751783085) (lf 106114751783085)) (lf 15503843527) (lf 136905372803303)) (node (node (lf 4228128799) (lf 3424613) (lf 4228128799) (lf 4228128799)) (lf 35737953542185) (lf 14966989007) (lf 9298240007368016167084)) (node (node (lf 6641602578041397330052) (lf 12080021509) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 33539064504349) (lf 52232909840411) (lf 2039929)))) (node (node (node (node (lf 1597603) (lf 70926889492541) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 16643981317) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021021) (lf 68725718605853)) (node (node (lf 1204243) (lf 3178773) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 16912449553) (lf 7315267629) (lf 7315267629)) (lf 106115691389089) (lf 13134568226422340206660)) (node (node (lf 828750302635278472) (lf 3277117) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959840803) (lf 119859653066816) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 59930565173323)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 679955) (lf 140203907735759))) (node (node (node (lf 1237127) (lf 14093889002893577404510) (lf 1237127) (lf 1237127)) (node (lf 57728185999399) (lf 12214919222) (lf 57728185999399) (lf 57728185999399)) (lf 69823350956091) (lf 69825364451359)) (node (node (lf 3556941843) (lf 3178785) (lf 3556941843) (lf 3556941843)) (node (lf 1433647) (lf 139648178307096) (lf 1433647) (lf 1433647)) (lf 5570617411) (lf 61029942616103)) (node (node (lf 120409073868947) (lf 3211591) (lf 120409073868947) (lf 120409073868947)) (node (lf 12148056213) (lf 125358956118106) (lf 12148056213) (lf 12148056213)) (lf 981897982156300482) (lf 130857723322538)) (node (node (lf 2885984291) (lf 3506553) (lf 2885984291) (lf 2885984291)) (lf 1531963) (lf 1761367) (lf 132507192107217))) (node (node (node (lf 1679505) (lf 1729453183732744256) (lf 1679505) (lf 1679505)) (node (lf 128105521225897) (lf 1966215) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117051) (lf 140202699612367)) (node (node (lf 47832446984211) (lf 3162411) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226795) (lf 105565196386356) (lf 12819226795) (lf 12819226795)) (lf 15369609413) (lf 130857387475110)) (node (node (lf 10537361557) (lf 3359067) (lf 10537361557) (lf 10537361557)) (node (lf 104465886920854) (lf 138553901154406) (lf 104465886920854) (lf 104465886920854)) (lf 15906480325) (lf 132507057873101)) (node (node (lf 55528357437477) (lf 3539327) (lf 55528357437477) (lf 55528357437477)) (lf 855787295844155546) (lf 991319) (lf 1007667))) (node (node (node (lf 1433745) (lf 3211529) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 12483436602) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751483038) (lf 7181475939)) (node (node (lf 7896026205551422750854) (lf 3424565) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607919) (lf 128655075131446) (lf 132504104607919) (lf 132504104607919)) (lf 127008023044291) (lf 136904835915945)) (node (node (lf 6375596059) (lf 3408231) (lf 6375596059) (lf 6375596059)) (lf 66524279119913) (lf 16040714443) (lf 1957999)) (node (node (lf 8412526040113757855876) (lf 12482723845) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738221977645) (lf 104576584816600607743361050) (lf 1693423836756508728))))) (node (node (node (node (node (lf 548883) (lf 8389615707) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 14362386518) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810925) (lf 122610245001371)) (node (node (lf 1433759) (lf 3260685) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 14630469649) (lf 129205167022243) (lf 129205167022243)) (lf 70922862583869) (lf 6913024035)) (node (node (lf 3825410069) (lf 3408183) (lf 3825410069) (lf 3825410069)) (node (lf 7084346957107568115856) (lf 105565599039546) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13356277897) (lf 136904835899561)) (node (node (lf 10805829787) (lf 3309929) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 14027448525) (lf 69826438324271))) (node (node (node (lf 303109) (lf 14020088513050138345532) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 17046741118) (lf 127005875298467) (lf 127005875298467)) (lf 139101174472861) (lf 14832853149)) (node (node (lf 3422740499) (lf 3227927) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 100065759117336) (lf 11879686315) (lf 11879686315)) (lf 106115288670369) (lf 15906709733)) (node (node (lf 50031738707987) (lf 3350935) (lf 50031738707987) (lf 50031738707987)) (node (lf 29140480991253) (lf 136352327729216) (lf 29140480991253) (lf 29140480991253)) (lf 12175328513094859710530) (lf 61030076604459)) (node (node (lf 10805829789) (lf 3391859) (lf 10805829789) (lf 10805829789)) (lf 136901614280857) (lf 6107586579) (lf 140203773485263))) (node (node (node (lf 11342651529) (lf 140203773386943) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826477860678565896) (lf 14362001415) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823350956063) (lf 14967070927)) (node (node (lf 83417800140907063963435012) (lf 3227941) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 117659019165736) (lf 3154468903) (lf 3154468903)) (lf 13356277955) (lf 13208337187768711561254)) (node (node (lf 1946378261) (lf 3293515) (lf 1946378261) (lf 1946378261)) (node (lf 30239992635415) (lf 138553095848026) (lf 30239992635415) (lf 30239992635415)) (lf 6241755205) (lf 68726792478821)) (node (node (lf 3422904355) (lf 3391869) (lf 3422904355) (lf 3422904355)) (lf 34638576115739) (lf 52232641470535) (lf 132507057856689))) (node (node (node (lf 1679533) (lf 3227907) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 17046683655) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117023) (lf 14967087313)) (node (node (lf 100615582834835) (lf 3457325) (lf 100615582834835) (lf 100615582834835)) (node (lf 8781505959783715651750) (lf 128654940913716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687948871) (lf 66527500738601)) (node (node (lf 14832378013) (lf 3539291) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136309) (lf 139653681234026) (lf 66524279136309) (lf 66524279136309)) (lf 6375989323) (lf 139104127639725)) (node (node (lf 95119098552483) (lf 139269) (lf 95119098552483) (lf 95119098552483)) (lf 104466155389082) (lf 1794139) (lf 2072825)))) (node (node (node (node (lf 1335429) (lf 8523833403) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 15301910628) (lf 56628540203047) (lf 56628540203047)) (lf 106115557187765) (lf 120960977551514)) (node (node (lf 139273) (lf 3211535) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 15435874321) (lf 1417261) (lf 1417261)) (lf 96718788228421268288241712) (lf 59930430972003)) (node (node (lf 101715094462601) (lf 3522871) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691421747) (lf 126456320278586) (lf 3691421747) (lf 3691421747)) (lf 15637979273) (lf 16175145129)) (node (node (lf 10671579287) (lf 3457387) (lf 10671579287) (lf 10671579287)) (lf 136901614297269) (lf 1712333) (lf 132507192090855))) (node (node (node (lf 1351813) (lf 16980353213) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 10200743943) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298023808194401697948) (lf 16980353181)) (node (node (lf 82814444134824463330082835) (lf 3162395) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686309) (lf 119856968712216) (lf 11879686309) (lf 11879686309)) (lf 869299194305052832) (lf 15906676933)) (node (node (lf 120407194837147) (lf 3522881) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363446580124630417428) (lf 125358687682646) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410282221763) (lf 109412288176133265261412394)) (node (node (lf 106113677893785) (lf 3539315) (lf 106113677893785) (lf 106113677893785)) (lf 136901614182553) (lf 6241804309) (lf 9372026984762366017742))) (node (node (node (lf 630801) (lf 140203706269886) (lf 630801) (lf 630801)) (node (lf 97318121824393) (lf 15301640199) (lf 97318121824393) (lf 97318121824393)) (lf 69823216672815) (lf 17114587351)) (node (node (lf 702645114753925252) (lf 3227943) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449468967) (lf 128654135607336) (lf 7449468967) (lf 7449468967)) (lf 1613893) (lf 128108608413863)) (node (node (lf 4093911069) (lf 3424597) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835849238) (lf 16107995236) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13758980293) (lf 68726792478765)) (node (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (lf 94905178124558541550600218) (lf 12617996332616565440534) (lf 1085498367919587504))) (node (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 11274616849) (lf 58827831894059) (lf 58827831894059)) (lf 140200551866543) (lf 14899970256)) (node (node (lf 118209782161559) (lf 3309873) (lf 118209782161559) (lf 118209782161559)) (node (lf 11215841098488869093392) (lf 139650057355316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14430036163) (lf 136904835916005)) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (node (lf 31339772715033) (lf 138555109113976) (lf 31339772715033) (lf 31339772715033)) (lf 7449862223) (lf 139104396091597)) (node (node (lf 125905692565667) (lf 10201636888) (lf 125905692565667) (lf 125905692565667)) (lf 35738222026781) (lf 51133398212635) (lf 2072757)))) (node (node (node (node (lf 1597575) (lf 2072701) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 15704563818) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665325) (lf 8389369947)) (node (node (lf 1319057) (lf 3326223) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 1966225) (lf 7315234859) (lf 7315234859)) (lf 106115691421873) (lf 59930430971973)) (node (node (lf 720660063086346376) (lf 3506491) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959873587) (lf 138550948364346) (lf 3959873587) (lf 3959873587)) (lf 127556637982856) (lf 61030211084387)) (node (node (lf 14966579351) (lf 3309933) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 712787) (lf 140203907735783))) (node (node (node (lf 319495) (lf 70927023726655) (lf 319495) (lf 319495)) (node (lf 57727112241189) (lf 12080021511) (lf 57727112241189) (lf 57727112241189)) (lf 1564735) (lf 69825364451415)) (node (node (lf 84672462880915) (lf 3490077) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906218149) (lf 16107372568) (lf 15906218149) (lf 15906218149)) (lf 4765294659) (lf 1892455)) (node (node (lf 102815008776339) (lf 3457347) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622757) (lf 136353804124246) (lf 12416622757) (lf 12416622757)) (lf 129206509461699) (lf 130307900137643)) (node (node (lf 7084274890716363292816) (lf 3424633) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9150418326558640242840) (lf 565269) (lf 9372026984762097385646))) (node (node (node (lf 9887797121271134814212) (lf 70927023841345) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168319113) (lf 15704342535) (lf 101716168319113) (lf 101716168319113)) (lf 106115691405495) (lf 122610245099727)) (node (node (lf 30238650343447) (lf 3424553) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 139649252048936) (lf 12819243183) (lf 12819243183)) (lf 13758931139) (lf 1071984270166769830)) (node (node (lf 6241624093) (lf 3473751) (lf 6241624093) (lf 6241624093)) (node (lf 104465954168982) (lf 128658296356966) (lf 104465954168982) (lf 104465954168982)) (lf 14832771277) (lf 13429788191944845393964)) (node (node (lf 55528088969251) (lf 3408255) (lf 55528088969251) (lf 55528088969251)) (lf 105016045559963) (lf 14430027926) (lf 1085497268139327664))) (node (node (node (lf 647215) (lf 3547567) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 12214255633) (lf 102816082665643) (lf 102816082665643)) (lf 7084410014100092207262) (lf 14899871904)) (node (node (lf 118209782210711) (lf 3277107) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849709) (lf 119858981978166) (lf 132503030849709) (lf 132503030849709)) (lf 15503909063) (lf 16175145191)) (node (node (lf 6375612447) (lf 3457381) (lf 6375612447) (lf 6375612447)) (lf 35737953542169) (lf 16040730831) (lf 8855504637150434525356)) (node (node (lf 8412490009117514285188) (lf 12080685108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570860085) (lf 104576584825608357357961290) (lf 8658034793)))) (node (node (node (node (lf 873787397950718084) (lf 68726792364093) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 16644087928) (lf 127005338443943) (lf 127005338443943)) (lf 106115557138605) (lf 8389369933)) (node (node (lf 1543675923) (lf 3195157) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 17046683665) (lf 4094009381) (lf 4094009381)) (lf 106115691323553) (lf 13134568226422340206628)) (node (node (lf 828750302635262088) (lf 3162431) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959840787) (lf 125357211287616) (lf 3959840787) (lf 3959840787)) (lf 58829979623499) (lf 59930565173291)) (node (node (lf 35736342749209) (lf 3309935) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703129) (lf 6107619411) (lf 140203907735727))) (node (node (node (lf 1368199) (lf 14093889002893577404478) (lf 1368199) (lf 1368199)) (node (lf 57727649128485) (lf 12482723847) (lf 57727649128485) (lf 57727649128485)) (lf 35738356211759) (lf 69825364418639)) (node (node (lf 29139004497941) (lf 3211553) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 98967321215016) (lf 3288719403) (lf 3288719403)) (lf 6644359235) (lf 61029808365607)) (node (node (lf 837756402579759250) (lf 3227975) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 126458467762266) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053955576194228418) (lf 1071986469458493610)) (node (node (lf 3422855203) (lf 3539321) (lf 3422855203) (lf 3422855203)) (lf 34638710399027) (lf 5839151127) (lf 132507192107185))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 16643981319) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372719) (lf 140202699612319)) (node (node (lf 47832447049751) (lf 3195179) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452267) (lf 117659824472116) (lf 16040452267) (lf 16040452267)) (lf 1026932878448541828) (lf 1908841)) (node (node (lf 12684861595) (lf 3391835) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 139653412798566) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 132507057873069)) (node (node (lf 55528894308389) (lf 3178881) (lf 55528894308389) (lf 55528894308389)) (lf 104466222637226) (lf 712729) (lf 811091))) (node (node (node (lf 1695889) (lf 3227913) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 12885426193) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588483047582) (lf 6778806339)) (node (node (lf 1253401) (lf 3473717) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 16107618358) (lf 106114751766697) (lf 106114751766697)) (lf 127008023109831) (lf 15638257833)) (node (node (lf 4228112407) (lf 3424615) (lf 4228112407) (lf 4228112407)) (lf 66524279119897) (lf 14966972615) (lf 69826438324327)) (node (node (lf 1368103) (lf 12483338298) (lf 1368103) (lf 1368103)) (lf 35738221977629) (lf 104576584825607806998102042) (lf 16712016057))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fac2ef8a6d022e034400d88750136025402e89eb0fd2137c28d48758136025403f8a2d00ba27ac38284df0df61404289407b8fce2a6a02dca851a5e18cc6988a8500b6177c536405b94ea025c04a805913d6016c073839b01a2047a02dc0d3150a165c04d8097012a01ec516805d13d629e407e830f0032006c05880b5023e0d7c1d783ad14e22a0402d890d10ea25642e784e10a321c1426f851280b701f402d834d0696082421b844308722a445508a7d10960f9c3d0828a9a632a143f58d2f8bba2a6a696c77d0fa134ae3be86c29a531df44244d2797aa1a7a692c2270db9348e11386d89a4314fc3084d1f93ba24be248887790ee24ba68ec77f0d85346e18b834a97172e2c4ba4d198efe1b1268bc3890965343e4028d0e9a2b036c689c4390695343e42d8d0e9a232014687c7471045343610486c69a17166c2ce8ba69a1319f43a484d30d392eee3be86d290c7270c431486590ca13445dd4bb1976201e2683c30f06953416405877f1969340e05f832c9a030fac2484cff86f20c441f5832a99fb1f4c54b4cfb8dfe1b4a440c88100ad33e638086b499ef0c544304bad886e0f7a430c861175933d6200885b104933ce061832c99e301e43c6889512d6267a677c26d04e217e42fb8123024e148c28f8ba6928327044a0442f8992153c26f442d885e018c2164ced8cf619f45ad878f16c532162c98c8499d708841334c23884e308a674c79b044a1b52673c39106a933960d9862f0ce5338e424884d08ce2f9265dc4ff197533862af80690c5e1de266fc55b09bd33763cd87d499b7025c04d867699b3184430485db016a18ac09f4bb98c562ee24c4c57d0ae21f522f8c827138a21e44c489a50e5217c43f24cd788ca21463cf885099ab1e742c587d499a7118c4264cd18752333e0da811c999b13d43694ccb8c9a19ba664c6f70da925b60da8c2e9207240c4b687fc998f16543374cc58fae0b643e64cc3842e0992660c21906b132fe3268cbd89e6176265dc7990da532e60ff86dc996f28543a38a0c996b110c41f4cb383fe1b52658c1ff06b132be4108cad98362712655c791109132a6620883c994f27544b84ca5888621024aac9b912a9328e4bd89709943284460a8a0c924701e42298893133a248a64fc4f70a3132761ce8c2e92db21dc4df489792da21b603c886d112d326e1fb83cc9933322c41e4c97984e0cca64ac13d0c21324e3c4883c992313842ed4c8f827a0f9a646c76b00d1236e43b88da91af26e446b4c8b983625c2644cc831049305601480271829321e3b787d6990b1dac3eb4c658ede319261ac4631869320e5c588fc990319ec3614c7f8cf61b1a63ec45706ad31ee11086d498f311b41f04c7792e6235263ac66118e71eac4244c7189ee1b4a637c1ff06b931b6170808c98d718ec3c288449237246c20648fb939223ea634c6450ba9319e60d883e92e727244b94c658ee201a2456c96f1159318e16f83e698c313dc2ec4c5f8efe1b2a4dbc90513aa24a2438c871136d22be4e088ae98bb26dc4dc892c98b7066423f4c59908215bc41f4c578c9e2132447c0790256223c458c9c31161315660e884098a70c142584c518b1a1f4a46cc3f1104921ce43988d8989f1f9447c89d51349313632b85390c21312e20a83e098931e5c4254c4789fa176a622c825188726d44e3c9c9138d310660d88f8987f08841ac4c3d8ca2175261dcb9f11f130e622e8b9a90df21bc4be4c378c66175261ac38906ad30ce2ca86769863193c2ea4c1398262362617c305096530b61f583ca98570e641ac4c298a761842613c877120530963cb8848984710940344c21936a272447d832e92a321d44a8494d9392253260fc97711fd30764d98c1b93aa274a60cc97b1365305e32c85da982b19ec3504c13934626ea608c58d0ce9233e4d888ce981f0f2c488c879122130360138025065d302e27b85d69813194433b4c0789ee1b6249fc9b1127d301634187e49807193c33b4bd397a623ea600c4e70d061e043614bff916a238e4ce88e297fb0c441fb832a97f721543fe4bf9861e0d8c104832f0d8e23e44bdc9d512f52fde33d869e97cb16045f24bf58f5a16040464bf3850e1d0a5f8c78f0e852fbe42a883e97db19f43a3872897d719f43a38be30e522fa64e28be793aa26225f2c2e501192f8e200885710452f8633e873297bf154c156806897bb154c3074bdb848225ec4ea88d297b315f43044bd78f3a21225eac97317a727244da4bd186921b145e7c90b1303268c4c04bcd841a083c5c7cb8f00152f2e1f081990c192f2609e860c978f116c1f0497790e625da5e2c0db06952f0e10483489783157c39d4bbf90de23ec1964bbd8f22212a5ddc86300152e9600581e117492ee63148068976f10743b24bb58e7a1d0c15c855300d12ece17081d09763223c5d7c057110721944414bad90be002a5d5c53b0e812ea60628ba780162e9602b885f138222025d1c349174326cc5cfc9d512091d963b3876500d12e7632e86089737103c1f04b99889220fa5cbc40110452e5627b85d2972713b45c8c53509992e3e03c88631386223a5c6c88f00f12e2e43889ca9713132439d4b8786da2c925c2c0ef0bad2e0e11086d89703011c1324b7f86f22bca5becaf316f70e0c5604b7996ee2bcc1bc8ad896ef0d9c1b68adc96eb2da45a786e116b1) (q (ReplayFast.packedGroup 6 0x226a49bc9c3132924d64e1894291bf270c46f48c59386231244fc9c3113d22664e08898923f270448f48dd93822372465c9c11195228e4e088a291e326e447848b7937222da499c9c91aed22e64e488b8926327244af49139392244a473c9d511cd24664ea895c830b24c40c2415992620562057c931015d23de4988918912725bc449488b92de222a47ac96f12c913164d184c4854b268c15247e5935e1f92479c9ad0fc923c64d487e491cf26943f248bb93561f92262c937098922e649984c4916f24d4262432191ee0c8244dc8f3064122664788320912b23d419042a591ce0a920c2c8bb0309056645c8158912722dc0ac40af913602ba445c899015d01e644a8078910f224c03c40579116015a442c88500ad21ae4438056801721ac005486990d2002a433c867001517c640285f099df204c6774d658cf635925e6c0371799338e0208ce297d720145f5485f804e217a6c1c67b1b05341642c8d0498bf1a0c62f4dfd875e368a6c6c0411b1936061c98d80920b1b8c4824bf580822fd2071c03501c50bc604982f085df024c17741a5812206920d1c09103452e664078b9883c7009c0f141e5804e0792070c03501c1084e01b8212842300dc1084215806e0852274c03909d113ae01c84ea89ab00a426a40438046010a022c0230089031e01280c697c7200c5f14bef90062fba5f6c80517d936de1548db6813302646fe4cdf8062337a280c0410a01033e01680ce81a300b4068430981320c22183c099060d0c3604c830c836f025c0db4049807601225f2c04117c903e601e80f881f700f407d422b807e08aa07ec03d01f90c2e04c830a83fb00bc0fe422f807e08ba116c03f0459137e01884de83f700bc0fd41f7805e07da0fcc02f03f107d601781f49b7300b46dc4d678a9e359a217c031085d217e33d86850d0e002c0f2885f1382230a6fec2a7061537ee03384349bf314e43044df78b0e144a6fac4ff0db930160da8678934f27244d38c049be706bc2594df18b0615d43ea4def8f9e15dc3eb4ded8a721e8c39d4deb808e14626f4c3651789263e4d1898e9bcf011c08f4de58756368a6f1c13b07c1378619588fd937223f24c5c9c91315377e0ad84ac9bbb064c1f04ddb8b2619d26ecc75d0ebe01a26ebc27f07bd223644680789bab14b439d4dd3855a0a2a6e8c6491099373e36083489b9b0b4416783489b970554196488980ae25ac4444dc982d619c26e3c7cf0ab21f526e2c3ab1001370e0d984ae9b83200c4114dbf8c8a174a67dc4f719f5218e431800a9107015c44188ea9b7b0a141ef4dbb87d20f7a49cc9c3127136e6059815d01a136de0e681fa9b6b138428c4db3839e0f7a6d8c047023936be3bf883c9b5b0a1c1ef4dab8ab2144a6d4c3e90955369e0ad83e09b4b1c344004da38e2220026d0c7590eb61fca6cfc537099936762ca87d4991b0f9c1ef815f17691dd63b68c8c8ee71dcc03387749b3708841aa4d998442339a6cbc31708920f326cacb99107e364e21e8af288f7089c1ae447988f6021c23c4d9188a2363e32088409b1b11ac5f24d8b85be0a2a6c4cbd30655361e316862f00d110ae0328067085536160cc847c9b071b843fe8c190d8d360623080eb06ad35fe58883f1164535f61b48d7b862e10e41a44d79939216646bbc9a70fc92f463418bd098db00fc6364d758f3e11bc4254d7385f61e7c3ea4d7188ea21326b7c311061e2bc26b4c1df1ad224126b6ca61011935ae33d867d16ad31de63b8242911b27044464d69983e0caa6b3c4c90a7d35963618ca30d39358e188832a9ac311b41ae4d5f900a1d1c4104d5d8e8a356e4018820929f26e44a74d598f4221224bac9b912e9354e1878d3d06c2354a6abc67b0dc628b26aac6830efe01726a9c9cb10f20d2a65cc77d1971243e498890e9aa3138406985da9a9f13842e94d21803602d46904d4d901620fa6a5c391096535263be873c9a8f1f7441f4d45983a20f269dcd3b1081350e418883c9a83310c3fe4d3f886e0d5269ec401104934ee60e87fc9a7310f441f4d378e021f5a69ac67d0d3d224644880789a67006c09e8d209a632fa43954d2f90120fdc41248d990122362695c46d109534360e7828a99fb19ec6864ca7904a077c4e88aa1984e0caa54bc7b70e752a466568824951b2084544ccad10792a16187832a950310dc4254a7d89c234aa538c77d109524160ef8bf680b7329c482405980b6193c02c4a2d83be1a824e9c7450d3901ee061832e80bb0824362405980b2017403d497f861e21be10487e50d8a21bc4d34959869224264ec887993722422418c9d900fb26e44bf405d80b22a8402d864515121664406895914ea20c4540805d14f20d9c18785e314da274c54b807d0dee1c3c3808a9114e22a3433d81df012b1f944d2887900ff23e44b8832f0b6e1a8203ec09b0132025403f807d0a321f5c3ea84f70eb61ee24e9c09b012a1b7c28c84f70ba22a4466886e514e1017602e8097012a24360778393023920c602d8645151220342cc80590c66184c04d809910b20de4486887912ba274c2fc883d108204843be8437087a29f41f0883119f925663f78058921b01744d9894b0136025c04a87fd0dbe146428d85d1099e045c05c85ba90eb03bc08e405d8bc629b202cc05b00ba0164322863080b72a14697805b150a025c04a805913d6) (ReplayFast.packedGroup 6 0x88c1aa4f158dca08243fe8ba11c49372e1888dca9e271bc4638488f86220cb41e683cb017a05f44474dcb87ea372a788c54b175d3c3e0ea832e9a070c441fa8d029e1b09ac39e4f0b87f2208c14b83ca9e1311342258b8c9e0f1d4c4e14e55862e3952782c45f14e93c0e1e583cf063e04aa780cadf1dff18cc7394a7594ea004c00b801513293bf665688409df71fa45274ef982f202940954ef78cf61b8c3504ef5916204aa779c8fd12293bc600a89649ddf00544d24ed986223b62776c3030fad3bae3bf8b5a9dd320f4649877d16b61bdc3e786d50e7a0b54181822705113b9e38f82749dcb1bd44004ee381de046a770cd631cc63b7e0ea8ba69dbb1fa45aa4edb8622272c4e288fd11e224441e683cb03921c9413a805103b604ac76bc0bd06613b4618883f71dae31644ec89d711fa271c4898e971cc634bc1e6861f1da222bc4404ed786220fdc443888d116a3b5c69788230c3e18844408ed99cc60a5c607cc0f11f13b5e18889cb138a23f44888ed107993b5639282749da703141984ed186223a5c19680bd02553b3e4c088ba9d9b1bec4004ecb8e162002764c7e915953b1e3f48b1e9d8b1fa45584ec386fa0c441fb89b51366271c47d89131a5e208c7418d631d2e0cb42a581d5017a16bc440888510ce239c45788dd0d1204ac13a83d09d831bdc6384ebf926a2e3275ec4f70db9219675d88e70d420c744324ebb8d0219fc4314eb99c6e06041a54eb78b3616744314eb5839e0a2261bc90713ae0d2c42080d3186d3ace2cb8b3a9d632cac21c8b049d5f239c4b8869e9d5b023c04982469d570f34754c1210c193a9e16282cf04813a963f68a8a9d470fa409083cc9c6f0d2c6e68e3701c53a8674e827497ff04ac5ff82749d3f19f45994e9d8b361a244784e9b84fa1cf2476c0a1025622d447682ee9d33165c4784e9786220fd474ac0c506593a4e0c684ae9d23005c009803e9d1f1cac2a287329c9f19f43c38e4e9207077c37389031ac53a360ef86a4911f0b2c4474e8b8af6359a744c4f70dee3a1e3c786d29d0b1fb459e4e8386fa398e1888e629d030cbc2d8c7df0b621a8261dcc3b13c939fe3f38b449cfb166c2ce88609cf703bc08c4e7981862a8a2d3c5a710cd34ee21e83831a7539de0778c0a9ceb2a3c5298bb09ce703bc2ea4e718d1239be2d289329cdb081c1018b8e9cd71dfc6a2cd450ff939a667f823f091d399e1c98e6581de0d5a731c3f31cc3076c1954e5f8b4e16940928b8e9cbb25044404e5b922a258467783ca9cb321dc4ee4e5788922f0a72ac4490695394e341877f1266275c41e4e518efa1f32727c69f171a1d245d74e4d889a112c5d84e4b862e38ca724c70b16d90a960ee83ed05da09b41524e47824e2e9a722c75b15d1390e4cf878c9c8323e44f24e3f921e0d2271ec311126538ee48c8be719de1caa716ce2d02510a963a582a49c73203c40a8b489c6f229c4484e3594ba38ce49989d69c631bd45a14e2f8cf624ca620c43d13ca31044204e2d91622e32715ce2b07060de455f4e2b958a0df456e4e299c520dc41be8ad89c532afc1b38ac093cb0fac4f24e27901e20345854e25862e0d22711c6610cc6005a710c5750afe146270fc43907e2123a70ec2871919386e70d8ac1070e2a9a70dc37306e22a8a70ccafd0e8e2be270bc193028138565aa86e715ad384e16f82e303a1384611286dc9c1f2d446888b629c1b0a1c6ec873c9c17376439d4e09811615ec3a189d50511381e37b86d29c0b20244028b109c07010401e85d69c0315fc2804d93900e20145a04d198d063462534cd9314d137fe21e844915e5364e4208a5d1b2535a66b48db796ce1d1c5aa4d77832604fa6b4cb6714ca2d5267ecd6b18971d1c34e4a69960e32945784a658cfa1a72530cb610e8e2d3a52ec449108129665aa8ad716be33f45824a559012200c58c4a51832e03ea526c19701f9292655780db15ed291607a83569483201c4048b0a947b0c241598a39854e1cf251ac065027d28c6020803f0db9172e2e5834c94571cec4ea877a939307344e44a23954a285e1cd8ad89417077c5fe49ff95f20e6c55849e586220dd40ef832a93ab1cec156874293930aa40fa49c383ba2fda4e0c6e31ad1007e50d801e935f281c4d749ad940626b24d5c9fb135526a651189a8934b287c4d249a3944e268a4ceca17133926564fb8994930b27bc4c2496f942625ba4b5ca0f12d525964f9896492bf27fc4af495d941625724dcc457189502364f5808c924f27a4493403b805600ea4d8c02f1b6d02661698098809300ac0244043811e010a022c08f0089010e0198042808b00cc022408d93ca023200bc0170119005600a808c8027004c046401f94ba007a4d7ca49003d26b6522801e935728f400f49a994ca007a4d2ca61003d268e534801e933b296400f49959472007a4c2ca31003d25be52a801e92d7294400f4965946a007a4afca41003d2576526801e924f28ac00f40838106007a040c081003d0106020801e807f00fc00f403b8076007a042c085003d00f601e801e80af249c02b400b924e002a03cc96b00f1251e4b58946910f2674443486b933a21aa434c99d10d123b64ce88ec91932674464489593622252433c9b110cd256e4d88984928726c44ad48c79362231a453c9b1114d22864d888a090ff26c443f489b9386))) (q (q (ReplayFast.packedGroup 6 0x10ca761c63b1925025e10a83f7087a112421b8ed1012e383c76d89031d85383e1fb843d0892203c18883bd0bc63cc450e8a5f15322c045938b5111f2309c60d89d10b2a34bc4118e0f0c26187c31087450ea619bc72686331dd1025e21e8449086e2a6c04b8ec39ee22c9a04bc37d042a10f4225844d012e37fc5558ec30c2e34bc4e588711ee53b0e5008a4314fe0df44078ec31ee72fec37285dd164239dc58d409786fa085422484371da23dec4e5887117f61b942ee8f79036a025c25689fb15f62bd47b9810f18153de602c8f789ef73b4402c85951a5e184c33c81b51ef327bc7bc4a9b842a10f476880ff0bc6287c54d8b271ef301247b94f7795722ac4481c37d12053dd63c786d49ee7016440785950e02146c35784dd0f9a1f5c3be830300d206cc33c86770c2618cc5448d2e9ee32c0404b8ab89997163466542159da208543f38449160610f45948f43872a3b2a654cc1f1ded219631d883c842b10f422484371da2203c1888215143e2a6c5b78b2710ca0fa4611862d0b261dbc33786790c6612940da87d315721df46548f3090cb2c0454d8a1f012e2ae41bd80c30fda21945a886251056361c0ef8b4506060cbc2cc84af11f219b44738ced0fa5085621e8449086e0ef410a85e31e862c0c5948abb1edf06d41c984b1056210cc0b68f638b2a19e27a1c37d07d2178c481843d08921fb402c8b1f141e2ac42128f43036a361c7aec5930cf13d0e611802b005a27ec4f781b50726047a10ac37d087a112421b82151206178c7a187ed1db72c7c57c80971561085621e8449086e08542f18f42842b203c224844b087a0fcc10a843700b21fb458f8a0f15f221946c3830309560e4c466c5e31561219602c883318ca06cc76d421586fa0c4434681df0dce1ff44da89bb136625cc47d8873181a0cbc7a580bd0b62219449988cd11d61a0433d82149ea716642fc4f49936a1ff27a1cb031652025c55d4ee186061f4a76dc4af1db31f2433c4ed78c8a3d4a10ac21505e20902768c4eb15a13a8673483ca97a72f4c1964e69837a0a4c13a4e638c8a39ca2f5c1c103c913ae7a485eb09d5319e76b8b8c910702f443345eb9cd2220c54a8a1914b618cc1fb880f0bd60dd41bd8b25156e06d43398f5d0c26174c6978b35138a190431f863718cd17ae1fb880f062217ac4e589c511fa244460d8bfd065a398c1e583cd107e31640ea80bd02fa0b2c448807910ce239475045eb87ee203c1888d2f1046187c3108ed911122ebc4cb85eb0eaa282c47c891118360f2c1e6883f18b205f41658b8c8bd7203c18885eb11fa3a7419680bd1dc117ae407891513b217aa75cc68511e139a61fb880f0622220c42089d913ae23f44e38d2f0fd22d3c0ef85b50661220e54a8a19101e10dc224844b087a2bfc592839510021fa436f8355169e07fc441837b156e06d425884ad05aa0ac4184488383be0fdc50588ff184e21cc4e882411a5e208c14e8f430c42187c44144eb9e9213ac7344c679db6319a73dc63f166d17ae1e5871b107d13ae5b4837d152a286452d83f7101e0c4473d84eb11f2309c4888c1b13a20f2c1e6883f1a5e0b2c0be85eb1da113ae5b48e7b07ee2a5452d863306223cc455b85dd166a13ac1be83f706220cac7b183f70bba0df4188832d017a3cc4407883f18b23dbc69789cb10f23ae27b7c37d06220fdc7b6c5b5065939ee1be86331cf6309c4df8bfb0dca2d642ee8b95166939ee21e8b2508922bfc1be83f706220cb405c8f31156e06d473d8f698bba2cd2734ce691ed23d227b5c1b51cf53da61fb880f06222da41be8f69108227644eb88fd138e0cb42da8d2e9ed310dc2248aff0bba178c59a8e67156d3d9e4e289190bed3d9647b89d09ec7276443c88711c4a08dc5fd4e7b872639ea7b0c1b50ce53d7e1bb8cf29ebb06d41d686770a12200244bc8970c853d267a48f5b8fce2daa7a4cf4915a13d66328864d1d213d5e4bb88ba9e9700cc01b8a4f19b7077c121409b9d5a077c5454097836a0e4c256405999b6025c04d80590cf124360da890c9e933d247a58b6a9cd32da47a6880f164a10f469d884113b2277447e8e689ea733943128f511ea618327aac53d14553d4e0d6813f016a31a2445c599062202f4093888a90f721ec0214f49901e2da45b5837d1ea626d47a44f5386fa286452d8483062225cc47d8e830fda2d3c0ef86e7065e1ff406185b1017a26ec4d9886510e621f44758043048f091c12182c105e13d4631286450ce53b4e2ff85f7024e048c30a8ba687eb0c441fa8ed29e931ff43738f489e9f39644204f4d86fa0dd45934f4b96d20df459283eb12063d263f68b4e9cd321dc5b48e6916493d1e16282cf04893d1615088229e870bc414e83f910453c162308f049e8308247124f3f8d0e080c3624f3d90fe221279dc7ed16e53ce634488669e6f027c0714f358586091278dcf1b03453b9e0e48ee69e4f23f41964ed783be3b5c75d4edb8622271448883cb05960f344e588fd1e4e01e44438b8d11ca22d476d859d1d6e04ac0ea8ed29e67320c6974f3186f633ca797cc8306593cb60ef8f2b8fd22d3a794c9cb11fa33ca793c025004e0cc2275ce7315fd12fe25f84ea9e4b10f44204f239ce62aea790c5790a7d3c7678e86089e3f2d8c33e8b509cd30fac7344f1d8326183a78dc88711813c6611486dc9e2f) (ReplayFast.packedGroup 6 0xd2c0698117033a1244496892911fa306c196883f18b2400404f8e3698cf215c401840113d2278c010890710f2271c47d892d13b22f8c7e3832b203e1244420883f18b20a842a58151058a05dc5d849eb93d6289c7e48a031b22319a71fc7e5041238fa633c9eb144e0034008800f011a26bc7de864512ba20343198fc9140627ec2218ff513de0c3c1b0802d005632944ec89dd10f221c443b834b0692034c08b819d092600bc3fe8c669f7b3f2450189fb13d6289c221800d0022003c18783611f7a034c1a5890f137e1f9c4d288590ffa1b7c7e28a1a9f7b0034008800f011a3fba70bc8cf0425364642c8c678fce287a631c2e508fd27ae7fa89ef001a0044007808d135e267e3278849109a0b944cf89eb021a03b4807867693d727ac016802b022e17640d58be4933f3fd44f7800d0022003c7de8fb9003d023680e87e70119017e7e48a0313f6017c008800f001a10dc21c884d1096257c32986550c92318a046c99f144e0c8c7e4806100be0044007800d135210d46c88c6710122014403895f133a25743248849109a1e9c3d48471011936467e48a0313f6017c008800f001a10dc21c895f109a0f843248e1698cf3f245018401203a267c5138011001e00347fa89ef0b7a40541d789650b2e27ec187836114361c2c3f48a0f03be0cac47c8b9f11ce0d2433d8fd903fe1b545094a4d8c2619ca4cfca4d0022003c0068ff513de40742de9015075e25942cb89fb061e3f2450183610646018402f84431fd226a421a880310ae408c41f8c591b22319c4cf834898cf27a44f18b8d126e215c40184010042241c4e388fb12662f8c412832b0e2e319c150861f0ea9267e008800f001a3fd44f785bd202a0ebc4b289fb041208044f489e31f92280c42b88030886408c62c8d9100f2267c5c6883f08020c3c1b0802d005600841a5901701ba045c431819d092224b474e878ca0471004221830f06c227644ee902191fa21e443b832b069208cc80f4ff390ae200c30b86371dfa3f1a526c011001e00347fa89ef203a16f480a83af12ca27ec1878fc914060d8421f82eb040a0d2443c892d149a289c7f9901f8802215c2474a4d93f63f24501843f06c20c3c008800f001a3fd44f7901d0b7a40541d78965040a0d2443c892d05d600b4015901f022e03f452681951099407e008800f001a067424684011fe54076008800f001a3f9a76fc1db1dbd3a561ff8e94a037194c424402f85d207fc015802f0dbe08ec13189f29a030d8421c8d00a0330b7c04687a70515405e4fd85bd061e3f2450183610022003c00680d301fa063c1a5819508720f844af5015805a00ac006811b023e062407e50139082316444b4ff58022003c0068fa91fe9404621a83e0a01f15dc0464c639c2e318c046500d833a19ca7e4cfc9143e3ea6008800d001e3ea47e2801e9f1b08247c6500b9e5e208a804c2db0da9401e11586dca00b0fa43098824a0071e144464fc99436178c7e4500188a20d2c0c088409fff02840944fc993de06d47e44ffd827618327fdc45101ae0d2a7fcc70f1f8b00c40158fc4923b04841f0440d881a21ac48e4ff787523ba27e4c031005a00ac008800f001a177408b89af0b2a3f242894ff58bc626927f9c7e713513fc63f58a1e9fdf17544d74ee9805a00ac7744fed8ca602327f5c4b90a493fa6008800f001a1f9c7f3c5dd1349102e435891d08153f9609d86110e720f9a7f1c4670caa21327f0c7fd11ce26ca7efc5e313093f7620a83de9fb7103c1ef414f8926053c2474fd98022003c006867d0cf626743d08a129faf087422f835a9fab113c6e6883e9fa70a1439e4fd18bba281a7e7c19d01a600b40158103022e27ba7e6c443069134e64078d389f9716e41974fc98ba219da7e3c8031a793f162ca851a9a4f1b9c0ef8d270ff93f0e0cc8fc183260f8a7dfc65317ad3ef6016802b0356065408a4fbb8caa02327dcc79f0f3a02327dbc6d30db21e6c1154fb58cfe1a044304fb380c200ac017826504d20b541854f8784123e1a7d8c02d00563b8a7d7c45d10993eb60628fab89a613445d34fa98022003c0068fa49f4f239c4e24fa58e16007a414c753080620a269ac1e11a691d863b1876100d13e8e1048685069a03744334fa180ca018c3bc4f9f8e16146a7cec4e509ce2e3a7cdc34b1f33243c3f24f978eb21f327cac5950a313e4e26385009f23241c40389329f1f1df43e74f8d92fa1b127c5c16107c92efe5df89069f130f8415583e69f0f25ec3624f85858e070c1394f8387c20f9416e8dd29f0310041ba81df1eff25d447e869f1efb1f841954f7b831a06da7abcf570d393de6306861102da15440344f778d020c4c4784ba583b22e927b9c1ff1a7d3dc6340831312653dbe01c8baf1c1d39460c780f89c1f15ac0c18b8c817702ec18a832c993f1b9c3fe4a9b8c6619ba10ac015002e00f204bced1077a085440b8097085a0fdc22484371536383c4818c9f1601383e54d8ed1077a085440b8097085a0fdc224843715f2327e64f8f6f1eed327e54d82151c1e3b4254dced1077a085440b8097085a112421b8a9b193e2c047b78ab8993f2a6c10a809706fa3b441de8817085a016440785950e023dec4e589c510e2306c5fd86e50bba327c0da86790cee05b43198433107a1db47284c9f80922acc64f8aac9dd306d408f4edb82da)) (q (ReplayFast.packedGroup 6 0x29e400a8013002e26aa771c3050fad3a4641f8c5920320b145c64e1d9c1a2ca442c8b729c1b215442d8b2a9c1700a401386a49c071b5436984f1044e01026ecc05713321d5265cc6931ef929b62248b9919720d224c2ca6d002a005c00989849b130c3c1b083489b0f2cc47a08b08801b00347bc4ce1801a3d6210ac00d04291d860068760991b00347484c67801a3832632c00d1c39020e0068082984700347054081801a020201ec00d007902160068084807f003401f4bdf801a380a020c00d008128c60068a308eeb00343ba4bb9801a361a5dbc00d19192ed60068dd8974f00346704ba5801a3192513c00d1845287e0068bb8943700345ef4069801a01a2509c00d17691d960068764941f00345db4a0782da05841f14a03901a18dc41e49f786ce0c3c6c487fc93e7134c2688ba492bb19ec016802b006225724f7c5950dee1452015cbf7138600aa4aece6d171a090414e8bae8063081c75386c4805f067433a402d83ba00ae0eb8ba680430764189832e80230e441ad400f81ee0d5a006c021005e0044007800d1fea27bc7d489a5005626bc7d883931406216450d8c67144d00ae008800f001a3ea47f34021805e0044007800d004227dc015838f071a3f7c4d2402b804227dc017802d00560044007800d0fd626942f185dd13de3b8c4d7402180420d7c0188a1f12ba27bc7748a0306ea27cc7fc87111f6525764ae85df140d25760188a1f06be0044007800d205226141bd8da313e500c61af802f005a00ac008800f001a0de41be837f135a27cc4f78ee312b900860178031005a00ac008800f001a3ea44d285e30bba27bc4d780ef022e008450984f70bb219ac28940219f8a283c008800f001a3ea44d285e313de00bc2ee89af1f620e5c4b286e703be00ac4868a030ffa26d44b980210b6e3bda799cf3317f93f4e3d28fd2a097063c07d50498f7a19d2823c6f918f50ff61fe81e106650616092843b03094116324884880433f1450781df12e623ec4828ef706660cbc15183ff0041410e0d080c102b141061f589e9862227024f1c4050c3a2092010cfc5141e27a4010854909a2278c440503f8c7a210281ec0f706b902fe20480bf066540ee31f8c92a07306b42585037827e183281ac46318ad40ce3bf8d4ca0630ba43e849e393c6008418a831310c140be2c687cca05b111c5d8502b901a18dc42050299f6200ba813c5390f261cea7e2c011001e00347e2801ea04b182480ec5830e7540660ba817710810c2e16b830aa02f11b442650158726403e0778c7c9fef0b841164ff1938e24aa7f7c80910453f163808fc49fdb0c544994fc9900a20927dcc183124536463098d5a93f706b4338495d940e17847fb89ee811b0b34046409f838a06ec195408d8582123a030c31b0b3a24ca02fc09f174d00be04689f71f92280c4fd8011001e0034017831712be1fbc4d4805f10ae286c5138d751b22212442684711f71017e7e48a0313f6017c5138443001a003c008808d13ee00bc3f789a90fba3fc43f587f1134a283c7f789b51366271c60d88410c66286c4ae8061104925764a6800d001e004404689f713f61fbc4d4831906361f8c3f087dd1f92280c4f489e300421014201895d103e1d4444288a110ce13447e8c5bb0bc6031a4aec9c713d2278c018802b0022003c010800d1042184c30b861f12ba22142ca85130c12219c270851d09a222e2030c00d001e004404689f713f600bc3f789a90c3e18847e48a0300be289c22187dd1fe227a44f180211fde26d44d989bf138e306c43b8823107e31644208491091e0b140bb829d1761017e006800f002202344fb87ef13523fc47f686130c2e257403083e90fd626947f789bf10ee017c324900e80c300340078011011a27dc4fd802f062e257c3f789a91fda184c30b895d0c92187c310831906361f847f88fc9140627a44f180210fd61fc430689a5141e04ec7e88061136a26fc4b98877201e100c40f8885118e219c268869d0d461b9c0f1500f9fe23f24501900da01a12427f6c00d0022003c4fd802f062e257c3ee808d13ee403c41087f1141e1d1c50d899d1aea1e44425884908e23fb2807cff1011a27dc4e58871201d00be01789fb1f92280c221805f144d3eee40289a6805f3fc480a802e9b23194c7dd4c678022003c00685e30bba27bc4d78c670c9e364280ac08d13ee3f245018011001e00343f787eb1352216c4d24ff1811a27dc7e48a0313f60db47f8402f811a27dc017890f137e403e7f88fef811a27dc7e8c7f10ffa283c3738a1b1ff227ca017c08d13ee27ec008800f001a0d2c069802f12563fbc4d287ef0fe226a47e88a0e9fdf02343f589f69f9f185c4038824805f02344fb8ff1011a27dc3f88a0f001a003c00887ef135227ec1a580d306923f245018fcf092600bc3fe89b51fa33fbc4ae8c691fa13fbe008800f001a166440389330cf617745098c0b135d39861fe8e609fd30ff41958fd98532123a7dec21f0db502be05e80ae9f370c3c1b08439102a3e6a4f5c28507cd267e2b586c2811b3fd44f78011001e003404689af13d6267c5134d919f722122030cfc9140627ec0308011001e003421b843912be0f7c80c885298cf00b401581ab01da045a4f5cfc914060034007801113d626a42008ff513de02344fd830f06c227a44f1802d0056110c401885718ce) (ReplayFast.packedGroup 6 0x1cf41f082a71d69450660d8919108220f42fb82d10ad233c289fc7eb15d144e62ef80c6a26718cc89687eb0fce2bb43f48ae30efa160c89c913f15de200c41e89d7138e450430b8ae10c9644cc53a514387be0f0c56d51419abe2b9c3c78ae8a27f160c32a87ad14e944e631987eb0fd22b8c5729139227e2bbc89e8ae8a0fb41f456d513f8fd62b943f48ae30cf61df489687e715da200c574883d13b225d403e86c309c21c2c2ca88010a22146489d84cf085e1a7467e874515ce1f5c3ca8741054e096c18351398dc62afc6fe9138a27b160c32a879f14e944b62de87eb0fce2bb43f49125225a44dc2c18a75226644c4577879f15d144ee1d691398bbe2a92898c05910ae2b74574870b0b2a3b2c1d683ab00923e4a896c0590caa06348988aef10ae2b745748f630e16165476583ad225944de3f587e715da44d45778653109629d416b8ae90e16367289ac05910ae2b74574870b1d9636741d683ab05fa01247108a74989719f462551338f362ba2898c65503320634577885715ba2ba41d58c52a24b1fac3f487e715da4494577885715ba2ba4897c0590e161654765866f075a0eac896c04922573e7c28c9129898e337a893c70b0a2144963f58597109a212457485ef85ca1df421b87eb0fce2bb43f48ae319561e5c3ce8d6b15ce29d4402874708ce11c40c8847515ba2b6c56c831707e222ec47388f1131e271448a8bed104e0f3428e85ef0c222b82891cadb062e2b62890c5510a7d344e1b08d12a23f3e9c410511d961a077c561511b8c2218240b0813ea23302d409f511780b221348768848a22b01640098214a2270b743a151118cf61b0c887c6e315a1443607480d1023d141e283850b0ac1442e07685d4a21308741aa510780b20a145db510582d210d2881c47321f9440633090ff8f4e212287ec7a9109543ee17287b2a1ef1984878c4f30ba53e6e3f38b5d21ee3e6c42482e521f643c487a50fb9f361f9c0c590fa977f2efc5e250fb8cee16545b550d9989e27927cdc7e721de2ce42cb87e916a619ec3f58aed0fea194c0cc864921ea2d1c232847308de2ca486c8b171ade20547cd87e501b6309c55d90f993ca37f456a50f78fce212c42686530caa43d43cf8b6aa1eb016400a8017002626a2280c50121e7145c28c855509bd43be8778c56a1e31e745b550ef80b2193c2ea88490ba643b60ca8be4a1d7011c13450e9808e099a873c2e3191b0164646507d82420f9a769c8151da529b618b8a6c9f6310047d840978646025a275c23109d534d61b5907c99fb1c5467e47b18e9634d23d7c7af01161ec2769c5991da53ec62048fb0812f08c404b4c41901e3102016c027005927ce01389f29f3b00e47ce4f0b90123c2a729c80b1ca539b601b8e6c9a4f0df46934e75942239d26cac80f1b293c964078f24a0830dd48204e6186ea39824e1c6e3138539c64088e709c13160c7044d1d8d063472861c80921853c1e3718f069f8b1e6c7e24ec3901a3b0a707c0391c1d3f1e42b8fc694bb203c52e4d97901e365a872c7a10db93f5e1c88fd69dcf0a5c7734eb585b63ad2728c0b51ca1438e02c80150026005c4b750e180b2005400980171359333666690dc97eb01643d58bf518da1b62825c0b52095437e3cb8b68a1bb01640098017002a28c286dc19706b9436658187e71601435e569822116b531b602c8c6c991b005464650d5862e0d32869c38908c60d52868c4491c49433e2008a8586c22a12866c46d06a9432e077838d06b1432600d813ea18f20241fb900aa18b030c1b2832ca1870fdc41150c18886362260fc36303be3a3460f8d62a17f07340fb50bd81de30d285dc2870e7942e610c8354a16f00640684d1b8872346a85ac60707c10b0e248849505860bba859c01d09bd42c6187834ca15f1a040dd869ea15b118c6734cc98f2e3322855c78b17de0b348514de9861e37a2854ca91107d3e4e7cf8f930a31429e14e82a30929429614d82eea14719ec36250a183fa074284fc39b01f542761c18c9e9a8f0da4221867b0dc6082436289831302243c4ed8d471f99426e1348267039607ea84cc1510921425e200830f0659425620290938c422092848c4cf0b75423e1b6834ea11b17dc410851d0e8a1cea845c36b018610041878bbf20f942260618332a10f1e2c5f7508593b220f2841c80907e2208a840c403091d41fe0e98bf6a0fb110c5e2507b8a7618225c1c6f3170541e628e8608a0ef30746a65075853a123a839c19f092141c609e83e4a0df1d1c34f506d9fe21242835c13d0c1d41a6418883ea0cf0c441bd89c0a0cb24cc4838bc4a0c736cc1154f0f86263c3a190c8690641418608f811d016203f282fc7450fa1417628c8f930a35416e39d85810999092622b824902ba2e6a124c7f100c6115c1c4833f06aa0f7c1f081cf02b607dc12484a8a0b30fc45785057860a1f3a82ac4270ec9172e3f185caa0a721dc2474ff786b23fdc1ab5051850e1d02827c417083201a25d9c735056e2ecc5db504d88de40a63d488529ff3157c0b680688b4f16942d34ff58f323f9e32685848db71b6c16a87d09c5b17fc2fb817b029638b27efc97511fa3df43504fc58df23ece10f86d49f630fdc2038453123e22027d4c9c51232272c2fc85f7078e1c8c4784f798cc63d66233884c9e831eb4774c465109538ee4088e3a94f3)))) (q (q (q (ReplayFast.packedGroup 6 0x2b8c33e8747037e27644eb88f1138e262c6ad8d110c26187c30b862115c2182428e873117da0b2c0e383c3052a220446e8272837f01643f587e715da1fa457187470cfa44cc4248aef100644b42cb8a73146e288c6af911f139a263c0df883d107e2fb4395863f0c6e190428e82c915c22e3430488df0c4e188c8a0828f00d106fe51187150fd644cc4248aef0efe06fc5748ae5010e1bd436a82e114360d12511c7150fd644cc4248aef0fce2bb4309861715c21824701877f14462ba4572808b010e1bd489d8c6d0da9380e02c861322661fac3f38aed0c2e2b84304851d0c1a1fa4571867d0e2a21245778803225a165c41f8bed086e26344c788f1139a34441f483bf15b604ec09a813d07be44ec53a85350a56021413d806894471fac899884915de2b9c3f38aed0efe2ba457286f50da606fc309861715c218242bc84cb0a7e227e2c8866e837f1fac899884915de1dfc5728ae90dea1b4c27087850f0e44b43f38aed0fd22b8c3a3867d100a165c53989f5146e357c88f89cb129e25547018b8d113e06fc511831b0632014443184d1227216ea701c641108205fc2e74a2380b244b43f587e715da1fa45718d5f139a263c4e589750cfa20143a38597223e44cc4248aef0efe2b9457486f50daa1b4c3c389f5146e231446f8a2315b606fc1a0831b0632218c13984d10e621a8c28e852303c62b841188611045613d409d8014837f01643f587e915c644cc4248aef15d21dfc57286f50fce2bb433e912d100a1d1c2cb911f1abe272c511897515b231ec701889b037e1a8c26785951f3e200433b81130091380e04e8e0294470c5c2ef8a22868b0164899912d0fd6212c57787e715da1fa457187470cfa20142cb8a73146e0af41a2863f0c6e19045708b8d0c12237c30986270c46357c88f8069139a2714147898f18362ba417b91410efe2b9437a86d50f9e0b6c11482b907be448a8a0c72b107e071c1e28272a2771fac5748a1b8e16016428e87eb0fce2bb43f48ae315ce1d1c33e82bd2266212457783450c7e28dc5398641171a18dc5708803225a165c4fa91450daa2b943bf903317da26344c7897511e227346ad8d110c26187c31083e9077e18345d78adb1386100c1ef8135157e2b7450d9056868b022c3f587e715da44cc4248aef100644b42cb8ebb15c20d1430986090a3a4024573913b228220f43bf8ae915ca1bd436986d509960b546e3853ea2831fac3f38aed0fd22b8c3a3867d13b2275c47889c71316344439883e904d6450a89dc7eb0fce2bb440187e915c610dc636884113ae262c5f6877f15d22b9437a86d4a0131fac3f38aed226621245778803225a402442084371f51402638a87eb0b2e44b4899884915de3aec57083450c26183409086090fce2bb4310861f057a200c53989f50fd22b8c4eb89c71226402421b82dd0e7a1d144118bb315b6420c1fc8add1112117c4728ad9062e24cc1e9868104e92ece02c853b0a6604d409e80691766020a804c9d71226271c3f58597225a44cc4248aef1d762b841a286130c1a1824299900902421f9c5768803220e2b6c89d8add210610f41f887451e1a0f3a89dc059227612b425581b305ea01a2804c05902be284c13c8068868b1fac3f38aed100645041a28ae7220e2b6c7d489d7138e356c41288d90e8a0fa45748add05fa451c3e74fa980b21fac8838adb14ba3c9456c8add072a0d5416d82d5095612c40b28a12868b1fac3f38aed1006165c3f48ae30cfa1d1c6af911f139627144aa8c1b108220f43bf8ae915ca1bd436a86d30452138456c83450b9d3aee15e87eb0fce2bb44018a73146e185c8a0914b138a306c48c8841107a17dc2fc85690a3a04840bd8b8d1d762b9c3bf8fa915d22b9456d86f520120f9a75dc7eb0fce2bb430b89f50fd22b8c51b91070e762b6c3a283c7024e3aec88f514b8fd61f9c57686170fd22b8c6ad8d5f1f9e1d1457383e915d2441c39e8adb05a623643e78add228f1ffc25551418fd61f9c57688030fd22b8c21b82dd1082275c4e38d5b1abe1d1439e8ae6a26744b43f585970fce2bb43f48ae30c6644cc8a08aef0ca61954324884b14ea2b8423782dd08e61194403861715b62b6456e88d9062e272c4e288f1123219f42fb8ae70a3a1d0a8a0c7eb15d21c2c896863322661fac8a08ae50fce2bb43f48ae315d216548a3914b0f9a1d148a98a75033245328a9cae90b2a19ec2bf864715c2185c6ad89cb224e14644ba8801099e096c34e86e3157d453602c87eb0fd22b8c319913322822b943f38aed15d216548a382b30e8a19ec401912d0b2e0634325819315c2185c6ad911f138a306c48c8679108217e47fc83c707c22b6a8a5c7eb0fce2bb457482fd05ae0b4c17b8add22961f343a2914d220e2b6c8a8d083229f32b4792514d8e8a1fac56e87e715da200c3f48ae71f421dfc21a883d07be275c56d89c72105452e3f587e915c62ba417d8abf05fa2b7416a82d305ae1ffc3e383550e7a2b6457391498efe351a8a3c70b0fa94506899912d0fd61adc89f86f50daa1b4c270857f2282192c53a914585aa36728a0c7eb0fce2bb440188350c66165c2de8a730fd22b8c51b8ae10cca185c0b7819903264504573867d0e8e357c88f89cb138a255460d85cf1082177c1a28a23944620028a0c61710061c548a089c51ab63f3c3a283e90f9e) (ReplayFast.packedGroup 6 0x1645d2882b036619d43e484b2a2c3016480481bf15d620cc5dc830322ba12ca804c1bf15d640248aec1b522ab178c552500980b2289c2c9882f0cf12fc6326865114e9288e02c882b1dc22ee250bc5dd15bd0f0e02c87cf0f9a0c0c2c98bb9144e20ca079c0f3010106fe3f58ae914461bd40df8ae70f1e1b5474383c30faa0b5450b84f514e9285e02c87eb15d206fc5738a230f1e1bd41e187cd176a285c5f84e89825e45825f8c1a70ced0f0e02c90090fd62ba451186f5037e2b9c3c786d51d0e285c6558aef0ae60f0c3af8bb522aa2fc416d8eb514ea04b43088ae10c6e3a228aac0590fd606fc5738ae90eba2ed451186f51d0e15cc50b84cb0a7a4554306812f026629d46748994a2ab01643f58ae9037e2b9c3138bb4878701643f58ae914461bd40df8ae71d0e15cc3c786d5142e1cec39e87cf0996153416d81cf054e3ad429e8a75010201a41e1860d001a05ac1f08195016d40263f590091d132b7c3f58ae9037e2b9c7448a22a0131fac5748a230dea06fc5738e870f1e285c2ef8aa5201213d42ca8a75226706ac33b4a2380b2288c3f58ae9142e06fc573870b0b2a2004337867702ce2ed43e687d722661e4c53a81ab1f273e4c725c05904b60122511c7eb037e2b9c50b8ae919562bbc3f38aed0fd2288c42b912f15b9288e3f581bf15ce285c5748cab15de2b943f48ae30cf61f9c5768a7313ea28dc38585d50ba6034c27984ef1c96288c8ae8a7502de03dc0c780f3032a2b641f38bdf15b606e48aa515d8fd62ba43858a170ba613cc2778e4b144645728b0c6270c19457602c87eb142e2ba40df8ae70f2a1cf45da87430ba613cc277875d0a7a189c306815b1865288e50b85d50fd606fc5738ae922ba458453a828505060b4c56d899501ea02d456c831714461cdc3e75161942e175406987eb037e2b9c5748cab15de1fa4571867b0fce2bb453989f5146e05bc07b818f01e62b645ef81b9050e2b6c8aac449062e455430986170c1a2b828aac8031ab6447c4e589c50b3a166c43c8c1b10ce0d4441f8c59059e2242511c7eb037e2b9c50b8ae919562bbc3f48ae30cf61f9c5768803144618448aa911ea2bb285c2ea87eb037e2b9c5748cab15de1f9c576877d22661ce453a8a2301ee03cc6ad8ad917be27141438c1b17322b6a725ca170ba613bc27985d50fd606fc5738ae919562bbc3f48ae30cf61f9c57688030e8a457439d87410efa44cc53a80f7031e03cc56c861117be2b84143859915b6392c5cc515d8fd62ba4385916122ba20028b0ca170ba613cc2ea80d30fd606fc5738ae919562bbc3be91330e7229d407b818f032a2b641f38adb08920c5c5cc89d910f20d2c8afc35f1d95457602c87eb037e2b9c3a2873d0fd22b8c3f38aed0ea61d4450b85d309de13cc2ea8ae90e1632ac577867b100629cc4fa8a3706be1f343e7859105a60a9c29e806914ea050c09780f701e60654440800d15b22f7c1f081b915b639f42248317126630da8acc9d7173145562cc8ae0a297112418b8350a2830394040513b835a19ca546c8031519285e3f58a17037e2b9c8999154a26f200c6ad8cad194944ce3ca8ae8a0fb065c0cc83569f530a9c1834a17a2aa44dc3f5907d0e8a285c89d8aef0c6606fc573913315be3ea432289d715c2271c8a551398ffe12c283ed07d226f450489b512580b219ac0d98bb50fa541f63f587e715da44ec5778803227218cc0df8ae71042271460d8841086e3ea48aa4ce7843a339a75dc0ab0251126e24d880097d3165c2cc8adf0cb22b8250bc1990fd606fc573873b0e7a15ec16e8a748bdf09ac39541bf837e44ec3f58ae9037e2124426879d0f3e29d42f781950b2e175456f41bf8fd62bbc83e8adf15d21c2c75d87e715da20143f48ae30b2a44bc89281bf100219bc33b8add0efa184c0b391591abe2b844e28be91836061c41f81b70886285a83ed07d1d761fac57485d50ba613cc53a81891865456e69c8cad21052fa6308860d0a3a184c5f68be91abd456630b86371511454e10d8264a0fb41f43be82d905be0b948a951578ba62b7a8a9c0590fd62ba475d8aef0e2a1f9c57687e915c61c2c2ca912f0cde1f5c56e8613174e215c15c8d5f07be271456d8c1b1a7141f63f58ae91d761fa438a85950cde1c2c02c87d50f9a0bdc5d34ebb80b21fac5778ae90e2a1f9c57687e90c6641f48a9877f15ca1bd436a912d22aa0b548998adf0f9e1f546e386451f4219ac0348ae10572166475d84af10ae2b728a9d15322ab1fac899914115be193453a5153a0fa44e431987eb0fce2bb43f48ae3010e44dc544514d84521b5283ec5830efa44e431987eb0fce2bb43f48ae30e8e19f4402913322822b7c53a864505b20b7c1728ae10b322a2442b8add20fa271441383e907be12ac56d839515b20c5c8a3c449228b24cc8a1c9d7108941f63f58599227218cc3f38aed0fd22b8c3a3867d100a29cc4fa8a37123238ec83e8f529513201454451398fd61f9c89c8aec95132a246af51418fd644cc3288adea2771fac877913315bd44e630b913315c2191456f512d83321b543698e038afe31b2511c7eb0fce2bb430986171437182457043c380b204f409a813b0a7214cc29d8a7500d226541418bb30e7a0b9470982b507bd0d160e38274837f1fac3f38aed226621245778803225a165c53989f50fd2)) (q (ReplayFast.packedGroup 6 0x1b5a8d0c67b0dc21a7243ac39710e941be33e906e81770ddc05d4eef80b2005c7774d6d80b2197432f8d6ca33f218c5d783131cc1467642590e706b9466e5b684431649466602c864f18ae21242388be50ba5413e02c904ea32f0ae415b833ea32b3fc4841519380b21d9439e4ef180b2005c77850ed80b20d6436c90ed0da946462be8611182e18240b08a1aa31f216c592518d816203e26eec46f07be0b7c4294c778332377248dcc771ded0a6e1b182090dc619ec0ef86a112e225e44bd8b9f11b6309c85186c706920d34018824106560cbc2b6817f053612140a9888d1235462641890a2a2f7455c5b988071691455e401880d168d44665b5880316d93fd63a0873b05be0a224afc059002a004c00b895e9e0b2c8c42c8b629c3b38745b74e89960e216458a4da5875636926fcc579099614f229bc01d0a6e0a2a66cc0590a663a240344c078dfe301a5f8c0f506b92fa60f58e129437063c88c457397e215cc2bd85791e0a455a2b9cdf917e23fd457085730afe18943044573a2f63fd45708a1b1bf22fc404485731366306c5f48aef086e402432b8cd90c220f6c3a08ae720663534572877d1c0e2ba27faca1b17e215cc4d98c1b17d22bbc21b9009101a40ac41f8adf0efa1cec573903315ca2ba427f858d1fe9286e6fc8bf10ae626cc60d8be915de10dc804882b2312286c3be918d15c2203442086330b0a1634574518d80b237e441585731366306c5f48aef086e4024304860f0c662104407880b15b62b9c09a8764943715cc4d98c1b17d22bbc21b9009107e210c4068633143546266fc882b17e215cc4d98c1b17d22bbc21b90090afe1824570902b09e62b7a6fccbf10ae626cc60d89b5138e2fa4577843720122bb440188410c6646243a28d5b0c2637e4573903315ca463427f857915be18248158ae0a31b06fc5758be915de10dc2b989b318362bb45f78df915ce40248198ae523121df436986a70fe537e68048aed0ae626d44e38be915de46243a28d5b0c2626cc60d8437100621043198bf1231a37e4570518da0122bb42b989b5138e2fa457791890e8a45e28c4c1bf15d62fa457785731366306c21b900915da200c420863317de1df45f8918915ce1cec29c857915c240ac8ab518b89fe174a8c4c1bf0fe62fa457784370ae626cc60d8ae9201240cc5728bf10dda32ec8bd51878dda1b528bcc6171ab52fc65f8917aa2ef1bc436a4f05837e17745754e45826a0f925f8cbf10ae626cc60d8be915de10dc80482e505c20b7475e8ae520662b9c39e8e4520122fa457785731366306c21b903322f22b9a722d00917d22bbc2b989b3183610dc8198ae7037e39143f94573837e2bac2b991548d5f1b8457245739e0a06fc57590090ae61ff436f917b22ee2b9457486e50dc22afc57180470b2a146c3578bf105ca461616b87d097e329d45f89181832a17528bbc05918e22e5460582e5033245da8bdc1bf142e2baa782c1bf15d63c148788a169e0b06fc57590090ae61ff436f85831c4244b40238ae50dca2afa2b9cbe91e0a02240458573230a11fa2b9c1bf15d63c148c08aa501120d7c8c28e2922f606fc5759181154a06d432685d30ae619da8c2c1bf15d63c148c08aa5142e460e0778cbea303178456f917f8c9a43c2782c1bf15d63c141af81bf15d645fc0ca818b023a011c7158d811c5145fe1af81bf15d629d463682d72302117c8bf8e2aa3030b5c1af81bf15d638a48bfd0e915d145f63bf8ae6a1d31c3c874517b836a011c830517781d20852782caa5070a0dcc56e8f0515b145d61b98ad8a2d706640c8860c97d345ac3298be8a2e70ba40a75169808e097a5f4d16b108e066480481bf15d645d48b48a7515b22b745bb82dd08de2b6c5f48ae70e7a1d148bb8aed2106272c43887fd22e62b8c8bcc75915d145de8b5819914ea0b744238be915ce391439e4be9a2ea2b648b5819914ea11bc56d8317037e2bac8b48b77108e4024409917715da1fb45718be922e619f47f05177a2d6066453a846f15b6204c8ba8ad9062e06fc575916916ee2b7421b900907e245dc3fe89b5138e244c84183cb0e3e2fa4499517795d245ac0cc8a7508de2b6c409917515b20c5c16b916915ba211c80486df225a1f3c57287450d06420c4e58be911e1230e46588c2a2eb11d42398a74a2d745ac5745171836a19da8b6c8dd110145ae42482e50f3a29d489ec18b18653ffe2fe85f702fa3ffa804c1bf15d64024577916b15da216c56e8ae9227a119c2328fbf14e945ae8048aef22d645b48b8884905ca2ba45eb8a75031619ca8b9c1bf15d61b7c370912d15c945c60df8aeb20122bbc3278a16a2df1c3c3eb516da27a2ba28b5cae900b220ac3f68ae320122bbc0df8aeb22d63efc3128bb915c2166489e843722da2124612877d0f3e1e445728d6b14ea2b9c370847108ea204456d8ad916ee0c5c499890712fa0d2c36184e10b8a455a8b6c6550cce211c53a82f70fa544f68048aef109a44f4425516b80b220bc8048aef1f7e2ee4181916722d3119c2328a74a2cf21348aec669095d40260df8aeb10aa21645768ae915ba457402c900922ca20cc5dc8303037e2bac25785dd15be1654511867705ca2fc28b2c059174a20ac8b0c1b31ec53b6602c900922c245944198ba503663b64259516580b22ee43349163860612ca8b0d00922c2) (ReplayFast.packedGroup 6 0x1aa495752d194aa203c58b52cf85ca0b7439e52af803a137c2178065255d4a8e9518b72a59b35ac96592c70c661a844b88c1b108249a2965cc8b16e14b263e98712a58f2cbc5aa92c58bba322a961c97112ee306c4dd88410ffa2dc2957d2af258306640c8860aa55f006495752bf82ba04fa95ecb7316ca350c5ae4c9b8622326a95dca6121862b0c7468b0c983f2d845898b4f16d62b4457f874707ee307a95cc11b023a058c06852b78d061b1295ac59716694ace2cb8b08a56314142e952af827e183a956c42f0c1d4aae6b592a98d4233f457381df159d4a9e71487fca54b2d8c5a88c4b16dd4a8e401880b16c94a865b88ad716ce2dcc5aa8aef0e8e349a70ed2571c39322e5b18b5116b62dbc8198c8b19f94a7e5ea8d689dd73bac5b1529d969a1dfc5a5529b96c633f45a8529996a6298c54e8b5d15aa2c0c576829b861e0a6a94bcb6d16b2350c5b052959016350a6b5cd6b169a1a0c5a5529396da4a4642b8b24a51f200c4028b66a5171aa4945528d96c22b445a78b6915d219f4693528b885e4a263238608a50f0de4942c30f17454a0e2178608a50320145b0527f8d52137a93ec41d00d149ee1af836706b229e293ccbcd069149de39e875d176a413c7225275832a063c1f3527385c211fa938c18f016a03f2937cb5d0c2e2cfa936c06500ce10ca935c1df06ea090a60cc6e1214630643fe52698bba191459d5267840e1e0c36252658ca21934910c0152441498e2aa855b0cf1498617c925f88be12c292ec3050df2099a92dc7930f2a445292cc7d30f9a0b4c1538703060d495e7068b2710ae2dc292ac54d0999454e0f49152a4a70c7c47352518f42214a927c1f1067d493607691149c8f048c72351fb89ee47ea925c2e10455388e07383ba9beb11d432a885298eb31d433086631bea03d40098473233937d663a86610cc637d4425847321b937d663a86630f5a1e5c7118df5003d31d663a884d109248f423984750f2e37d4924c013003d491e1fb90c31eca0f32922c0ef0bb2315c424847517c9490e077839306b549063cf884aa47f08741ae523d88e611d400b523b843a0d6a91cc2f904bd46963d591a4a46f0884603523581d60d6a919c4fd008148c600b801ea45f1004248522da1ce1b62915c4fd0db948a622b83e0a44b08841c886f92449489e5138832a44b43b46cc522385ae1f4a910c013002e268a90fc58303320b9400a521d88c231b41c4845f222a0d6290dc7a50f46445290cc7990f36445290bc7d50f9a0acc1835215918e2212909c7750fa148463cb884ea41f14ec7fa45ef8bde0f7a829d05313a148361c58d9a9beb089c00a87ab1be9482e0b281b6a413005c0098015135d481e1c58c3ea40b004c901c015003d480642d8b5c9d5323641e686131d5147fe1c59108a3fb1b541148ccca3f71bfc36b51f98f561eb488a51f7a39616242c2842f0a2533663258cd8a3eb1e548f9c2fb0fa1230e0dd82c70526230a8f8c3a9036a04628f7c2d50611400e3c39002a3db0e4c63e51eb9aea212c3ce911490eb1ff42ee835f165e21d4565837107062be458f91e9a19603bc7328d8123cb32fc636487586be011c8f28b1f06da2be443a90cb01de06ac10e8cbf191947960238cd1036a03b46f380cd23ca0be417f911500d213cc32685890a26479e2ad8670a3cb011c66880e9036a379c06691e7121a2be4069825f03fe4794254840f22962c328f3c1f103d201a44b5858f09de135c28951e5808e3344076917f18d9478e3fe85dd06ce0dfc5978af91cc62ac2210c421083e01a28f0c1ff0412432c57c51df8c1a182409a853300d13c46200808d091e0cac7f482331187084c46181e480bf215c40184430d7e1a1402f429d8802215c401892d1396276480f849117c634f414e8e9102a23c428eec39b073201226ebc41b1bad476e8ed8aab06da2a9a8edc38506e62bca8eccab5070a2c8a7bdc6791ef619ba8ebc81310222c2a02fc40106c20c3c41f89d913ae277447e8879138e21dc1a4834b1a7a2e5c7f4832d013e05542a5805e851b0aac1464d438efe350c68c51d593ca19ec62751d390e21ff2141c2830029474624c88470ce9473e3d6884aa39b104c2088068a3971bc466651c9883a106c03451c78a3e2ec2698c67d1a221d1c69851c5958e1b9c59751c388ae0d528e0cac707062c6a678c83f18b233c283ac2a320e93f6614f8fd884030da418c82011f9946fe13d83de983b1ff460e8d38a37b1e4c3ca8012a3771cec3a082df0f263bc28dcd1b915961b945a551b98dc21b9c566505596a61b9c56a405980b241527fcc0591ff1003602c800c99c30164670421580b208523b0c0590ec1319e02c8c6698cb01646324c2380b2308a00ac0590029004e02c8012802f016400b4e2380b2388a3bac0590ee9363602c8d8c977301645dc4bb780b22eda5dac05917692e9e02c8ba6974b01645d24ce380b2338a513c059144d287e02c8a1e809301640244be580b22f92034c05900d1284e02c8a128ecb01643b24a0f80b2283a8dbc2a3081546d68d98b530fce2d428d9c7ed0fd22dba8d8c1bf15d61fc45a851af8b3616745e64ba38dca08245d187fca35b01641ef83e104fe04d403451ab86560cbc35081530a9222128d4c6e103c22fdc151832aa34f1bdc3cc91a589ea1b5a8d1c059191a004c00b80150082))) (q (q (ReplayFast.packedGroup 6 0x4dbe13f8740a58b4b143128258a58b09642ad86f725864da426484c70a1a4dbc3878437099e1b7c9b886110c4e04ec1ed83d700d22eac6b585d326e6074c962845722e24d345a88b7116c62b4c5ad8b010d42328e6518d54a6e70aec91187c10b0a005a9b8d2c326d21324263850d26de09640cc8efd259e2e243c980169dfb066495186471dfa005a9b7c46f08e2005c32e879d0b094ce60cc93389d3f3a7c59752ef802a4bba9b6c65926d62f94424536b8cb2174a9b4c25926cf1aa466f5365a59e09fc39e87410a721eda9b1c3db0c214d860ca9114a5871aa4961534390124d049a18d2ea6bf0dc45d1535d95ae2bbc7988abca66b4cd45b6535b90b22c929acc62700d14d5e2cb8b38a6ab1df436e533b81124cea9a9c2e510914d4624e8676a69f0744041534d8bc61774556534b95d234bc58953498bc62ada8c7d18f16d14d1e5b4918f16d54cc62c18016a5874b0c12c93310c024cac0cc8cdf003a382400b5345832a064405b8080a6873d941e5534187ee0fc456e4f15962e2c0c5ae8b6f1e2a2b5299fcb0d11b22c7a911c2e524454cf699b8b6aa677022c2405333a5924cca99cc0890322359c30852c384b218949615335964a21645b452c384b2337c286842f099e4cd4998819925864c0c30986df1dfa1c2c37d8b6b1ad64b249818437266e4a4c22f864516262d3c95a8aff062e3d5a77ec2d705ca3bf43e98b6a9dfb0b5c17286330c2610dc3e992c9255e208477e8b6ca66309642178cdf00364cc430853379ad620844e589c512ea306c97a869d253a20fa99ac01b266219243085333938e20845b5533182c2064409f42598d52096251ac36d0ff9096612c8a35085e1d041ed860ea65b1c2c37d87b684b31aa451a825926594cbe57c837315614cb621792c126564b5c7048608a5af10bc96b532b85ca1cea51ac6a914694ca64189032a60f2f249838608a64f004c2bd906a9e23027c788532596ca2c0c5ae8d5515a94c8e9888b6ca48f0c4492352fd8c8e488400b801325fa43d2990c5dd24114c7e3da90dca63b2c5c5b98ad509d62bb26c3caf51b0e2b1a98dce2b0ff94c6658a8aeb06220f3298bc3f116494c5618883eb07994c4e58a8b63166e2d6c57583110b2e1a0c7199032a6232ba47688b12a61f2c8c8198b20a61b2af42f18b70a617022c23b53098efe2112983cd670992021288ed11d15b545f68be8ae4a6032d945818aed16722d7455d877f1bd2242442252ff960a0d9c57752ef8cae005c0098bdea5c7174c88a80f509f2010296dc0b501f54a6e42a929aa54b2d945cec77f16b928d651a842f173a4b6c4194b9da54a10bc9608259173a4b8c94150078dfa401a961c647002d2e7612c8a35254a1c2c5ce842f258210dc96192ef099e1b7c94186330c8e488400990f51dde29e442a91350e1e0dc477852fd90aa2692961cb9d085e4b0421b845725864bbe30492e38c8e492600b9248a587387426786df250618cc323801321c23bbc387913507063bc25cec42f258214145ce80170026445460b92090bba3e9477752a5946a0ef4217843705ca0b8422c846f05ae11a4307860907ae20cc95252ad9666177c55a4b7f96fe2c041b08b2696ff2ddc5bf52a58a1a141426786330fa6191494586dd25ca1fac9775135a5464b0c97a884113b221c43fe92a4946b44d421792c1255a4a2451a52d78c1e28d600b8013146a137a89ad1350fce10bc30482d705ca14343e992cd8c8a4a2a95dd2bb101e202c58852bb9632204c5b3528ba5ae2cd2864c8330fde10ac0af90c909bd44d6043842f0c1218cc1728437099e1b7c97f86492576117c94586fb0e222db497187eb16d6307e60f9134a5174c0c28782d705c2143421b84cf0dbe2dac32292fd25164c0438992cd03a6097a980c2e105ca4c0297cc0b3257d4aee21786090c9218cc16b82e105ca10dc26786df25f21c445b692e5260621044ec89d712ea271c5b592bb037d4be623c93030a1e14342828437099e1b7438992f90fe54c1647b87e4a607381458b881316c94c0628286dca5ff0b5c172850d0fa54bf624e8678a5f72984411528ba5162da297cc6df1c3a0e2c12f81d30cde191496652f78bba2ce297acd6916e54bce032806708614bbe6b592a30dbe4bbc3868b6b14c22db442089d913ae25d44e3869d10464bc658f840115c54bbe951929925de210496389d912ea4aaa977cb5515de2c1456b8b5f165636dc187836308022702976c9d910e24a9a957cb6916d64a2e42a8b6c84b34a2c95782590d5a4b9c9758015027606643058d67050e1cf437887010f6d4bae17092e985020742973c46f08e2005212cd2af2516007421b84cf0dbe137c217806500ce1554828850f0a0a18240cc921f002a31b4140845908de11a470882590e221c2c97387ef21414b9e31992e325cb4a4c5b552e3a54635ac5b692c7108227644ba869d259329845b542598332005423482d708de11641408c6d00324b243f780d103a207f412c864501fa046c7bd52e1966e177c55c52dfa3b61ff296ec3d710654b6e1eb860ea593414421b86df1c3a4b2c964870f25b317743228b34a593487c964529f96e62d5494f92d2a5af17745b452c795962d2c5a68af9206620c46aa52a3a51e4a8a962ce1d259635ac96386a112ee26ec96992c525ab2b1c84e8b1aa5a72b5c84e8b2aa55f) (ReplayFast.packedGroup 6 0x4e56324866ea71f414404293118e764e743db49fb8d5210ba2d1c5a30fce27ea980d3ef183f08a41aa49fba7ea168c35486fb0e221c2c26f8065085e143466f93e704b2133c36f93f3277627ec9c58679036a4e545b68a9725a218cc3d79311183e4e3c9805395872a4e529f9d3f50b461c4438593f2a72b4e541ab53f58fd6168a9f9d3e726474b949914a97a73a409454b53f187ee3cc29f7c39b1ef54fb62248afea7d72d2c5668b2113ca2b92654c1df195227929f4cb2108722bea9f3c2591ba1168e35485a2a29f453c46c53e594aa20929f1c8d9195a34e29f0ca55104a4d0458c8adb1f8e2c1a9efc5dd16114f763fe838327a14f6e2ee8b1a9afb08246be53d9a6824e8c56d53d781d644529eacb1311b22c929e9c9cb10e21ff49e8837107062bca9e8c5dd158d4f3e3228608a79b3c9459253cb9a722b729e4c0db1ca94f1e4188b989d9f2c545b18ad316b62c0459b83171aaa1a0c2cb8ecea78b18cc33953c1812e2baa9bec84127824df29e1cc8d222a0d6a9e0c77f27694efe1b38ae8a77b4abc98853bb8c8a4ac29dccb9915fd4ede05a803c9d633ac458c53b5961e10f459053b388862c1a9d8d2590e79409629c9024a75f0bd415d53ad85064d3a9d5c28303a1004601e803f0021407629c901ca7532bbc1bc8b2aa74f10f458953a5a1c2257c7929220a51314e4944534f8e7a439c9a787b693f7192c4fd427587a20f341648274a3a720248e953a388022c1a6efcc0d13e9361e0af8dde85132c2457a8b1b0872361a099c0630266020c14453a1a42a078a9cfc317160128c686e8e1114612f4e5e987fc816302c401e539d8e760b7c3a0539b86ce0dfc5535389961a2e6457c5387964a3c9458953859366306c5b6937995fe2974589533d961e297457d427984f2020c998c21703a14be657f8ae906ce0cb297ac2790e794b3613c8eb48b47168c9669384a5e74b6c99852e19716430a96dc21d06aa0d741cb92daa5af165c7ab529b86aa4a5e0ff9296a50715f46b35123960e110c57845a399be448c2d150c9835a3d8a2d1c5a321921e543c992d6a19343242d151d387ee0f4289ac2830e79448e2178f1c82733c7429981391acb192c3064139825e04e46b280689c470d741aa8e2300792f565ea8ef6a19310bc39d4d659d360202651cd6f2245312e1ab8355007a088c88a45a38b46337c941850d085e183c0c986450cf243245cec1b50b974d3497045a3a67a096426786df270a18cc66f864b0c8a143c28686f70e1e168c2e58b9d16a22d8c5698b6f16022d6c6518cfc973b2e7470e8679036a4d325cec5cb25764e246259379254e0d7c83081b514d23c544ec897510f24e1c43a45cb9ad64aec5aa8b1916e22cec5b992f51b6e2d7c56b8b05062e25c410483711eae25ec5cf85cb0d8d168e6b586450c8e192c66f86332576133c9cd8b9d1c3a19e40da934d143a297c54c8b1516a22d8c5698b6f16b62cdc94d87470efe25c46b28c1b12f62f9c27284e7108a3cfc3958f09078a218c2d18f569933178455d4b9d899e337c32586470c8a4e6c31992bb173a2d445b18b6f16b633f43bf8c98973b133c66f864b0c8e19149cd8d6709be183c03380650c664aec6bb8a1b25f24d4400c81f7173a0bf43e9877d21ce20f489a835a973b4bcc5ce835f067e38aa89ac9d906be474a5ced2bb226a1ff49be9383136a26cc4b98c1b19fa2e7441e539b9ad62dc459d92212736387433c81b50bc22af29cdd2f512ee27345b98b6716e22d54950929f1a220e2417e8da8a7331e6c9b44c4ba26a1ff49c789b512e6312a9cbc22906b94e5650d860ea70f4e1c67e8371159d4e4e9348b70a6f34aec9bc93891c361ff29c8cb7716fe2b629c4c9b5136625cc60d9389189621029c7cb1708922c0a625d3870892312a9c6cb5516ce2dcc97a8b8b1abd4e2e286866ea7132c5c5ae8b6516061dfc5cc4c4b98962c329c3d38715f1312e6258b10a70f2bf470c8a64a70b337c9415383961a10f458f5381962e10f4594537f8efe34e29becb11087a2c8a9bccb1516021124965537183be2bb299ec50d26794da617e87d2a6a3004c09f533d8c924ce666f866e9e2b2c5c5b78ad516062ca41b884391e294cc6646911506b94b1621792c38c92182277ec439163d35fe99f88251abe35fa12cc6a904b11a965ac877f16c1096696193691dfa4ce426384c90d4a09642ad8613099e1b7c286870b0e221bec96287af0fce4cf421b845908d24b94998533d802e4cde3238584a6632db495192c9266e4ccc4be9324a58b0074237845d26e20c34308816107b60f5c03482bb0fd607e2352c6a90d4947de16e82d705751a9696193690d4a3bf62648741259e2e241ed861103324cc2352c2590c4a4b0c9b4933904b2156c287850d258a131c2648613086e133c36f92c91dfa189c034937925464abc99e86df26f22da430883d707b6006c37f91f70ba603f435293510fe64df419e811b26994df619f82bb019e127c08e46a596d211fc16b82bb03a64abc9648b4f0d4a25dc4dd937b8bba4b528fbd2af259210dc2348457002e0c348fb87f3057619dc3be81d3036e2da4951929f107e27644ba887910e21a9443a53798dbe11bc22e936b002e16143d58d6b268e4dde964937326eb2cbc2ee8b50a6e71a744bb89cd16d6357c5b04efd9dfa4dc6237865d002d)) (q (ReplayFast.packedGroup 6 0xdc456245a3854e0f7a1ecc27707bd0d6e2ba85830fa50cee5918ca515f9097678e9025273a005a09cc3d90b4604e419d825913523a2c8358f1d04ba19747d28015050235d48dd83de84bb168c09c835b0fce26a47458f1d20d60ef419d8259099e1b7c9518fa50df6097497287af0c8e191400a828107be473435492c91ad627ec93184a505ce088c94c8b6d22622d3c95a8aff061e3d5a4fdc2f921090d6e1ad83d993f618221adc1390fce168c516835b1d163c7409c833b04b22f541ec865d002a35d48ddc6a90df6502415a871103f90f662d18139145a0d6c745860f07d22f5437d83d90c66133c36f825d237649fe951938b0d4a20f44eb89c7237f4bec5b551bba54618cc36f86ad0dde4a5c0e850b5a5464af25eace8b20d63e92516c35b0272168c12c8a2d260e46fca134a2d9d163c74385942d28410d6e09c85a304b20d6c4d48bc90c1218348ef813b056a213438585390b463e94a0893ac9353097412c85a3145a27eca0f435b8b4609641ad92c50c110d6e12e82590b4636b485a941e84bb1c2c09cc5a304b2097409c835b17aa49fc8dd87ed135146ee32492ae97ab20cc6e892ae86b709642d1825d02720d6c35489a9885e42821adcdad10662f545e489a5135221541ad89a297ab36b485a906b1e3a020c32492fc827309742d1825917aa04e4954813904b2168c12e8bd5145a507c12c85a3216a2f5209cc70f237609642d1825d17aa28b4354941506761b7c09c4a2da0a2181c9ff4139899e42842a790a10c0e0f9c13f82850e7201a42098a2d02724c9a8ddc25d0b4609646d6870f17aa09742d1833b04b21b7c41991bb0f2242d439d51bb8c6646ec962c54f23594aa6850854f209b428430393ff07ce09fc142806902d2007c8269326a54342d498851bba0d63c7439d91bb134a26544d189a90efa506a850c60f07b21d02826c197016d2f5612e94150b460964304860d23be14e413f8bd50e1e0f7c13f813b17920ad49a7813b209a480a5eac6a9067609742d191df04fe183409d86090a72505412c84cf0dbe0f7c5e48411056a28b46328e13002928b64d2899512d625bc4b2931b03be2f521adc79110a509762d1833b0d520d6c12e927f1d163c74516883308361054286870f03fa4fec0458583060e1f4a516c5a324fe3a2c30781351e3a28b412e92c506b61aa419d82591c3a191c00a828105fa0f7c20880690aaa1f4c873870f214128b612e870f1459421610b82e6945b4aa42d192a1282a4b14354833b0dbe20cc31984cf07d210549c98a2d15d62d8c5698b51210a2d6a516cd6b263626d44b993bb10162d345738a2d159d4eee98d89b512e635aca1193bb22fa1a840ef8acd0efe2b3a9c5cb5516ce4ff45b952a98d520cec3f952a184ba505496285a306b61aa46b583bd0676096426786df0c121834a13850d0e1e147409d813504f60f7c1f4841b056a104495192a10ce206dc9c5942f26364aa4739941903fe503a954d31b136a25cc6b593bb25524dc4350542f95d62d8c5b78b2716a22d6c3bf8beaa83335ac95089b5137625cc4c094191a321b1c2e08b32a8332d749558b4aa7174b1c94c93fd2831097635485a306b60cec12c938b1d163c7412e83df1b6626c432392e884bb168c12c833b282a1aa41ad92c527163a2c3078f1d07b2143c3d787130032191c322801525e6085c93882e704ba4ae42e5542d87be0a043238014a8571a9441e54298f3e4da2962c6a9258926b65b18b6f27fa2d421add4150b460cec12c86df260e18cc745906b1e3a26944ca808312de26741ad942913461dfc4058d4525fa21644198415135950a62d18649260d509e304860d0a9e04d4034542595fa110c59154239c563512a10ce8b283f41ac00f435b807a00fc1af836706b626aaa0ec13b07cd49fe304854f24fd506e401837d1a89505637b9414a8332d8c5a68ae7159e2bf40ef89f6a82f15fc2c186dca82b1aa42d1833b09be10bc03386ff20d63c7430481fd003e191ca0854138bc62ad2a08d2e9044a0052a07c27b03a150361878afea81710045925409909a212c32e8e130f6542160ef8f4d0efe202c7ef9084a6e34dc456a540781060214040931ea80b2c842218afaa807262c395540196d238ac3fe89bb13022d8495b8b58a7ff0a1c1f352c795f22c7c22192c6a5872c7c3a38b2286774d9c3f592c30b4609644fd906b27ee1bdc9c58647003e0054112828125d20cec1ef53fd99fa2e2c68853bb96a22b2c58f929d27754fee00a92e91c260b543e953cf802a088c97452c38d52137c03385a30fde143412c89fb20d6133c36f93cf25861c3c9ca93fd27f64a8c6b581d303ee07341ef83e9081e38749ba929f0d4225c44bb8c1b137627343048633107a4ffc3bf8d1116b94ffe5b18b23213a2b3a9fdc4cf0b4609644fd87ef20d61aa426f93cf25861c3c286939527fa01949fd8f63081e06d49c583df019e191c19f84a70fa60b7c3dc53fba72a4fdc9e7906b0dbe38749ba929f0c12191c9fd801525d2088c64591498bba2cc45638b1b1666452457a4c8b964e322c2218b00a53f387494f8b70a7fb41449fdc9a50bba26ba961c5a313f64fdc35485050a1a41ac38992c3003e41440f487af266e4fd29fcd19b15fd4fde09d864b0c154fd6974821724094fce2ee8b30a7df177459752e9a5d200529ddc3831a89) (ReplayFast.packedGroup 6 0x14ec3008533209a4a82355c7010d56446450346ab8e024abc36f87fd10a209649dd92990d564e3c29c93af132a0204041803d007e49ea503c2590e024abc428938d27764a649c7905b0a6614e414381ef0e7a477c03487b7259e281a94cc13d24622f243089365259e14cc29c80692532004a82dc25920b54e369c68b6aa77714ec266873b0b024c429c6d3af271a416a9d7d051050e074429c873d05c61eda9c6c9b5138e04f49188bc90c224b3c2b986130a72004c69e845b1649416e9c6853920b602129c6d3110a76007a428c8510e022db2657ccaf107d21463f88850a6ef13bc26653759cc62aaa9b5c60d0c1204d4297806890a31c244285367a6ce2daa83cc61320f14a6e1af8354a46304f45e48f8924fd214636f8701246218cc95792a310a22da4a1589d910e21a946a292a706be4a6a918c6df0e022144918813b001b3e2400648518d4a4a8c957885116d148c63559230a5db49fc33952318e0248c45b452d7882236cca074bd580ce018c7c48bd5027a2e4c95552318d4a4a8c95782590dbe214496b800d026a01a491892ed25d24f3c6d98b6b254e0fa44da89c7104a184c9acc58f0cdd4bb62c3852b24fe1582918c6a510a200349769230801b00341f052ed827a04d404180690a5e1334277928aa46348c41458c8ea5af1b7c95792a30d4a21443d7825900ce018c96b827717aa0f7c15882e703fe1b7ca0052d7a55e4a8c35288511f1204f4918827b03a20f7c0ff8411280148c69188b9397260212428c43710a220fc22b92eca533065494c52ab80263bba94cc16b016d4a1e93f91dea50b4b3c6de527f8c464d626d4d2cf19171e5488349ad88b24bf24b7c88d11d20bc24b2c535002d2146715931b136621c460d885090a73b840344851a61e20fc8be885120662a3c5298a11053a2d72428ca9314ae285414e8b648d532d7456a8b6f16522c0c9438aec8b0b0ad421a450f932a26ac4b789a512ca0dc494244db96b634745b1425982721bec12c44c9802e04ec30842598272132428286f70ba64a2a09cc1390c4a096214dca5f15322d6c569829b16a1096612c8dd109b604e42ad86a909be006c286842f099218443138c8a89b704e42ad86a90a1e1c4438584df0a1a10bc28284c90c26096426786df0c22189c09d806926de1ebc2c2801710a249fc26d4851a59235ac97292988a1f1aa409c855b09be006c286842f099218443138c8b04b204e42ad86a909be132428289ad26d6189c034842f0c22143c2868613099e1b7c09d936f1ad6214438992c910a647348b882ff19a612ac1ce934916a22dbc5b18b01166e2bac402830f25ad214e9648d6b00d24d1c6bb85cb0fe6413c0f883a307be0a9c429825f26ea1df40ff869d12e225dc4bd89cd2146357c5ab4851a272214400b49ad8272156c35484df0992189c2178611003614344d68c8b827e061c33b49ad8272156c354862700d210bc30984cf0dbe4dbc6b5938d135a4abc9bb49ada71a132428689ad22e2172a4d6c1390ab61aa4387938d085e137c264862700d24dbc308813b003a14343098259099e1b7c70e929f135a413c1ef82a91b5219dc0db8c8b071a0d52645cc8b2293452496349ad9aee4aac4d693ad964e100457552aba7b64c6c4da8973138e4aac7e38ae2a71b13249584da99b5208b29c5cdff1d614df64128d76a6e719b42575367904a502c574535b96ce2b9c7e38b22a66717745b15299a6e62d3a89cc79d109d42163a38b1ea04b010401e85d8899309646e881390ab61324385902504b21894313866925ca01a435484df258a0bd489c5025a7ce13243f386a9204a132409c86010c66184c26786df19be4b149ce86fb271a4a8ca15933313ad409638584c89b530b6c84244c982721894264429b85362c02264c6452516192409c855b0c4e01a4334866709924b143258da90c26096426786df05ee1f4c3be86a9204a4d6c70e929908421fca9adc6492546191432586331aee4e3441e89d7138e35fc9f283e92531409609c855b0c4e01a430182591f113e067c089ca9b53132409c8601273a4b126bbd2f716dd13269b381398272132481287e70c1236a409c84c9003614343078d7702b619e2962c6470c96005a26dc4db003a07e426b8bd49b534b1412c8dd10c8a36a4972850d269f19e4989c1b526032cd42ef8ab6a4ff103c1d086ac9b5304e42648f1d0c8e005c12e8259204a37443078135258a36a438884c91e3a191c00b8dd12546183c09a8633099e1b7c354850d0fd649fc5b6942b26023a2a983ce8b16d949fe96489d912ea2d3c9838a6515cd36a631984cf0dbe136c98986fd07560be46d4927ea627136c96492a3099e1b7c3ff81bf169e1ab41f4930712ee27348df530794ca3a3456746ad87be0b4c25544db8d5a136c5ead1cd17aa01a297ec2fd095d4b163859024867720f43bf833aa04b04e426490250c114af69de8b6ca5532c5498993c115a53bf677e8b0ca04b04e4264860f204a006c6bb815b0a1a19e294cc647095e0bf400b5297a6fa20f28ddd35b16d9409609c84d7204944c616d82df0db9409609c84c90c1e04d48128069083620ca842c2d50575409609c84c90c1e04d478e84d70d52191c00b825900d209dc3f9904f07bd3e962088bd49d174fe44204bd584ee4eba5becb0108862c9a516c1df15a527ee5be89a986da))))) (q (q (q (ReplayFast.packedGroup 6 0x249667e85b31abd114e2b585c108a60b245f08e8f097613a429289351279114e2b58039030601e44488925127e114c25e84e9117612ec1e28732972718cc1c38d191a3a08d42e0906f16723c8c99245ef8c661dfc5948af30b8f41e469f43bf8fde1ff44d98c1b1376260468e89b5137e21dc3bf8c1910160efc6a244bd8ad6171c25e84e8877f40cc0c184370ad625cc60a82030412081c0ff877f101634241df84830bde29dc1c483548bdf060c2b5898b0406082410380371c1e01e475b89251266114c18f83c51cda12ec5f043bf886e262c01b880b0646179c1df8b8d0122024c53f8a9d092a34e43a383e90bde29ea1dfc98b138e00dc4058eb71266226c1de83bf1a224e0244dc93511be226a43aca1f0fde07bc5658a1f0dbe179c5c98387156221d468c91e127dd21d64c18981121e26ec43a4b9396a6293c5458a0d0efe202c6b58bfb1a8a26ec4d98981183634749338f3f206615ac0c18891127e50dc00385dd09d1287e0f78d6b0dbe50d440b8b931526295c50a8b4d16ae2b9c5678d2703be0df43a287fd136a25cc47d86a10a9213447308b2319ee0a3c7418a1f1622393e20a883299ef0df43ab8993132e22240628f0f19ee0cba441c1df06fa1ff44da89730d4213444dd898110e600c447d8d271e7e393c3ee91a9110539860ef837d0ffa26d44b986a109a2349c2a489bb130221cc01889bf10ee26cc60d88fb1cc21e244ae844720ea3c043ab87dd132e3a54444495d86fa22344c9875700a246a418a895c9e0341d43ab8993132e2234444901907fe1242730c1df06fa1ff44da89730d4213444dd898110e600c447d8d271e7e393c3ee8e61110746ac441832e9c9f0df43fe89bb13023cfc36186c51366306c4da8d45107e15ac0c18e0f1cda3adc7f64b9383de50d46b586df10163c045668ae51696349c1be87450e961ff412c89b31836393c8f1944d108210dc04b8b0f082a20cc5c983e0a89b1df431986250b2a1f4c41984a50ce9478e1be87fd1366306c4058d451a9a18cc21b8097161e1054006883317270f7c09d813d143e09dc13d8b9321c5393e5728acd06fa2d2c0ef8b210ffa26cc60d89b511f625cc5088a53151e202ca26878523c621042238e4f018a0ffc19951e38f0a1e1c3fe89bf10ee26cc60d880b0bce20eca2885dd23c5514680c849107d2513e3128832a89b202ca118d44a893061c0ad81b6a84718cc953c625198d478e5298a8f112d3c0640581ef1ad61b7c2f3877f2846120c8f18abf0ae651244c089bb13b64a9c3fe85dd107a3c049f35449957e28dc4fa8a730efe202c68c8d1d24ce355479f81ff15b234fc1aa835f0ffa35144d9856b183640cc0c18e0f00f23adc492893308a60c7ca1bcf9d112d478e8f1877f1016179ca1b9449130226ec4ed92a727a2178c41e8eff154551265378a3313e21dfc4058d1903fe5134a248d44a89b0d7c714837f06b22a8ca25c0ef27a1512668e856b1a32202c3fe89b5136625cc47d8c1b0f6234248198183059a3dbc03c8b8d1d2e0314492802108a63adca23c30f126550de3bf880b06fa1ff46a28c19136a26ec4d98973131621cc4c08c1b1a3a50dc81951e38efe202c5458a4f15962b8c1be91e31a8a26ec4d98981183634749338d55288d508e0f786df263626ec4c08d191366306c81982cd0efe202ca118d1d0ad600dc43989b5131623ec4b98e2b1ad6179ca248c15289629cc55f8add1c1e355479f843d1a12237c49a8eb71266226e44d80070a4a1ca4399874b1f09512e16681830ad600dc3d8943714de2b1444680790886342444088d1018a008410854378f620b342b5880b0136025c69381df286d512698d89bb13023474270877f1016508c31985d327dd511e819856b0306025c49154458bce16f4a21877d2881510e2ca86451dc249fc337544197f626cc60d89bb130235143618bef0ad6060c44b4d3f92fa26d44eb8d190ffa40cc0ff835f1a7d50fe2ca9170a87b115c1ef543b83be41baa1ccacb00ba2be2a1bce0f0d421d2446f8935096e3e142928be0a0f3262c4e38d5f20f22fb2a1ac1ef0fe550ce68c8d1d03fe13841aa835d0776043c28945b98b720ccaa18c0f509de0102a17c645283150b61c48ad525ee0e1c8f48abaa84f2d6468c8b60a8434874255541fa43a0d5aa0dc383070a2a8a9e5d3cb15b54ee69dc8b1283df1fb438081ef16d9217e42f893281cf039c01e54198bba2ccaa0ac6850d854ef62ee889683df1fc40f787010e124ef2a05c6090c22189c50d5409a2e22af2a00c91513b20f2c41f8d4984d635229fec3f706220f2a7d1c6871f454fee2f18aa2a7cf0df41c38aa49e6b081c79a53c18c6632429c6c1ff06a94c9e3208844999f2c545698b6316b62c0418b8d55041211244c1890f06920d441af836f01a6333c55c531183422ec2353cac306e22bc20f7c6a703dd4c1e8e692a18c1e1cdc1f252998d4a20fa93dc411055a0f7a901cc1b260d416e574904d972e2c925becb7d16e1407609a8434932b19745eb48518f3a1f4a0f7c7ed03dd1aae2358469002918061f382e7027600520f7c2590e0221440f786010d5640744ca8a07a59e066495541efa0a20a1c9d785330a721cf40f780690f6e04d496793fe8d574eec94c89a48c031fc442887010d56407498886010a7626549678199264e480a4cad01d2622) (q (ReplayFast.packedGroup 6 0x26fc43b89b512ba271c4019095137a2fc44448baf18b223bc5c682ef02ee124a4dec7530806370243ac59518d203dc92d8875137942fe2e99099871213cc277921d148a312a4dec5d30baa13cc27780f5226a4092119c2830c6608d436f8595046642743fe8371070e249445686230cdd249611c937a915b165475b91710cee1e4c3ca81ad130908ce0f78595050619ec31982350dbe26d44dd89bf12e621cc4c08877027224941918fed115a08cc8498b2921020e0c4de50938dbe108475b877d0f821e4c3ca805d21ea2c0c0d68d16840f081c3c590a2a10310dc9c08d51a09e46b24dec67b0c664bdc4de8d511605270e4df8877136a25cc4e1502d8a961a724dece63124f178c55d42338b2a3fb411948ad8b2a17341c1838714fe45c453545cd8126023c36f8245041229dc2e68a7f0712108475b87c10f2650822e6c0930122249c2494233936a25744d98c1b0dbe26ec4c090ab100619ec78786330bce2fc441f8c590efa17749de90191d6e08cc1c18371070e2c6c11cd37515e508ce3198eb7030205bc4da86df0cf626ec4c08f0f137e21dc4de88ad13662e7c2f385cd046608e458d4eb78b2a274c69fc75f1dc1274e03481b325d926be210845704920f7c13f8068847318cc4e98eb6846725cc78386df0cf63c3c60a89c7212a124c2488baf11020fc449e8d3f1cfa24cc44c80a3013a001c27486c7046608e434f81090e8a40b45848aad135e49fc03481b10ce526be13f8e9b175626ba816c5d309e613bc89a80409fdb1d7429986230ac1249e0498091086e10f424a8a7b07d20f7c6d683e104fe04f493f907b124d3c8e4df8877136a271c2029099104925764e389730ea246842a38d5a924b1b7c33d89bb13023c3c4da8973182a21cc47d86330e2a2e6c4928aed26e20df44418e611a4e00c4350877d0f122ca42a484d113a625743208b38924b1b7c33d89bb13022494787c039006e1b1a492c8031366306c2f38bf1107e1df462c867b137626048558b9f0c6617746c88adf13a638ac2e689249b2319ec4da897319ee3c1c60a89bb1302271c0ef8a1f0d422ebc440888509a224f469f8e7d1fda219a492c9b3183626ec4c090ab100626d44b98c1510e219ec4928d911d6f2bcc7318e8f8bc62aaa6c8c29d15b2398c8aa4bf18cf626cc60d89bb130242ac41d818321461b0c01b8d90973729cc1be809a850718cc0f7823516962b2c95386df0c660cdc4d98c1b16a60a0c3f943378ffa17742f18371165e2ac47398af885071b7c4dd89b3137e26045cf88771d1e200c5cd85e705060cdc75b4b9b857a1e2c41f8437089611142278b0d163e2be42078b9b04920e2409d8bb5204e4f0a19bc6330ac6316481d856f0ad610dc59786c903fe082457c85d317e231a41aa84ef008203dc19b93aa85071f84401863302de40640c18641030220fc597877d0d7e274c1a88b1f15f20e0c24885d307e231a427984ef161a03d401e828324ed3ade5278a8b27793a3e31985951d1e0e0c1c38b1f22e22ac2747c5e70dbe2a2c5278e8f0bba3ada780c5330ac10bb617690809d6f18cc5978d5115f2398c4664e8f9376260441d81830d8a1b0c1038d918ad64ef250fc4092125274e2ca944310eb19bc3af927e846b07bc36f8a1f046a21d46c841398dbe133c4e981389b232b3c5ab8b4d1ad61fbc6c84e5d855242fa6c8cd911366306c9518e5d16c936463fe942f1b2139764208437107a1e2c6498a1514ae2a4c4da8973138e3c1c67b8e0f164639741af8387156a06d47b184ad0c46108272eca9314ae28546498841107a1e2c4e389731e0e33dc7078b232832249632289249c1f42548164875846a2d5c0f78b4d143e35ac3f78874938741d44e148758dbe383c4da89b318364a8c43a4e0f8c662b3c6c887fc90eb2d9456786df10e935464d98b9f1376260410486c71aa20d3a43ac63310ea36461b8838715fa2ad42ee8e73166521d64dd8981215618cc52b8a9310ea2c8c2ee8b33124b16544e394450e8a3644337487592e633dc4dd8981215626cc5cf8f07138e285452b8a930bce425443a8baf18b22e342e68641124a2cca69fc009040613a43634cf789a61d4434e492595fa398ca0945cd84121b1c1a785cd0302225a43aca57152620ec9999440846b202c50f81ef0dbe08d45668b4b10ea34fc4928cf69a7f1b7c4da89d70ffa21041af8371070e10dc57d8ab31cca4fca492c973138e249243acb4b0dbe2e4c4da887519ef1fbc5ae4b938c661ff41b8838715f62acc73993f290eb18cc4e38d5f0bdf184c66344538ace3faa11ac80b143e07bc36f85e70efe21d411a89f114de114c41e89d900fa34742e387ef15a9171e405883d13ae262c4e389d912ea2a248378cfd1a222fb42a3829f02ae159472e8fea88a71fbc22944bd8efe202c3fe8c19136a26ec4d98981183634748198d050ad611140c180791122234449f8211097a071449944538c661dfc56a907912fa347427085c10ba62b1a1dfc9b5137626cc4b989c71302306c8378cfd1abe344468e90ab20660a7c2a381571edd08d66b583bf0fde0dc43bf82350c66114c53b85c7153908d61c1877f101620f46a189d9046a25d403e906f264a50b4594445386e20e0c3bf880b1ad6179c2f7897d13ae34748198b9312e225dc5f384528bdf0e0c1b885ef12e6271c492942d1605) (ReplayFast.packedGroup 6 0x2d6c5a88b630efe351c5b78903100619ec54c8a5f143a18fc3208597113611145c688df046609cc79f81c71f7625f2119c7470e5634c44c6840512ea08ca44dcb5b16c61dfc5b7880316a219ec54c8a5f259640cc26989d913ae01f4478898b1a32499c79f889b171934ee5ad8b630efe41e42e9897d09c2136a60ac46b08d24aac29c879326c61cfa5d4c13d246231341f3865b050a004a1a2c34528692e8e5b788030cf62a6452f8a1d166e165c60a88030cf62ea44ec8c9317452ea647e8fdf1eee23c419984d1062a2ea260ac61f19ee2e2c9be4ba39006272c14e8b9b888a383a302c78909ce1b0a1a2c17703de2d445ad867b15a618141a24a07943617524b4c45908b64aaa302c5950c0a2c544b4864b0c8e4aac3ca936892d316544b484210dbe274c75b83030efa1e4c3ca92ab035a345c58093c700b90d1638a8b6f100619ec5698a9914be287436f85e7164e240c1a28605162a4544792914f0ea227644eb862110f201f402b88851afa25245808b9b166e281c29485650f121b0a5cdc64510e9281e33d859712660c7c18e886709a2139445b49c388d626ae23492aa8c0b16544b48d510c0a191c50343458b9a2dbc31989030e2a200c54c8a5f143a1b7c3028b15087a0fc444186210c3e2ebc4d289d913ae21e403e8d7d040e2c041a288751cf526961f8843d0c661c544018a9914be287462c883f0f160d145c689070c8235f459b88751601240e7838b8b13790d164b989131e0e22245d788e5171a05f41e783450799220e58a83f10c661c54401867b1532297c50e86df0bce4f949f189cb138a15bc3c5897510f233dc6be8b0110ea2cdc3208597171a239c49a831f063a14a44318f9d09a222da302d04f0c0a2f2483d8609134a14e41438da907ca04ec7774605a4fe09fc5d5907107ca269430290508c8714ec9bb45b9826a4c1a19bd1cd235908d60488093092505de11a81ef02ee0cdc5668b4b0b721d6c31287ef254e20cc572864b0c8e0fa448190e31b522c3a2dcc5b90b9b16444b445b996ba1b7c2dc8b2111064fca2dcc8030706427469d89b513662c3c4b989c711f6306c4208437235a0fa48278dc1104a2b9465c81df0b721a8219bc17703de08d419b86430eb6096431486250b2a4a9c419864b0c8e289c2e68795237a4b1400a896a926f004c77846298eb614cc2c886290ac122b68d68dd724f9190e3ad86df0c4a16543f792a7106625a43258647144e4c6c4dd89b31302306c2e6877d0f2a46f4873884321464b1400a8ef1086e082471189aa8b9b1f4c39e82d305620c1a19bc17703de08d42e68b5310062b2c36f859512d2190c45689b3066e17743228b2e915b2c7c2ca89691836270a321c803149e2a2c38a83831a761ff46a28b0d136a26cc4df87890f16271c47d8c1b10ee42544208437088e2e344468937117a46b41f4904f1b822094571861f0eaa076c85383330186068a2e6c177046a173456a86df0b2a25a43218ac527a2220e2f186451159190e5378a3313e2120c32189a9070a2b045518e6327a1190e40187fd1a8a26d44d987890f16271c60d89bd0c8621022e6c177046a16544b485cd06be0e0c1b8837d070e220c322864b0c8e4f6c2ee85cb15ea2b7c90481b508be108425649c3907a1df4429862722c1220e33d8883137626cc4c08c1b1736200c4e14b9b8b2a25a4594909315d9270e2ca8969107a1df475b823927b5220e2ca8969115a24922e6c2350b2a25a40bb86df0b9a191432586471336220c5cd89c290a72ed44294b9ba5a2200c59490f5239a2e4e3ca82fd08b2449425749c38ffa26ec4c0867b1e1e26cc60d8d45192621043be84370bba2c6c90482fd224a12bc59c8d9108422b7a4cdc5dd1505220e241867b0ffa26ec4c08f0f136a25cc60a871511061f7496888031cc243d45768285209e42041ef8ba308d22c0a441c4830cf626ec4c08f0f136a25cc60a89b318361c544208b931e0e266a2e6c1ef0dbe1ff44df8877137621cc11a81770b9a270c36f867b0ffa26ec4c08f0f136a25cc60a859512d22e6c4018b2921263adc576877d11052e6e36f87fd0b2a25a46a2877d1d6e2ca49ed89b31836210421b8c930dbe19ec4dd89811e1e16544b485bd10ea36445348d5115b917362ca89690dbe17345cd49c389061b7c33d87fd1376260478789b512e630542ca89690e2a3fb4783899b13853fb636f87fd090626ec4c0867b1e1e26d44b98c150b2a25a438a8b930fba200c7308aed21022e8c581887525ed2e4e24189bb1302081c33d8f0f136a25cc60a89b318361c5464988410c86266e8408e6115d9190e4e3895d1c1d05de31992a702ed0a0e177814e82ef0a0c11a86df02ee2b345ae8b930c66266c59083830c85266e4d98c1b136a271c2ca896910063adc3be87c10f261e545f790e3086e06b425790050ce925a63ae82591fd9190e4d98b9f183626d44e38973100628445298a8f0c661c5436f85e7090642544de93f30b7a21d457d940517de31644cd80751b9a190c3f0823312d1266e4d98b9f183626d44b98803112e1e34800899b0fc208ce67b8bae82ef0a0c11a823315aa18cc2ca817727a2178c43a8aa3158245c44d441778b2a29bc51989f10cf618cc36f85e70ffa26d44d98973183604e47f68177158a3adc3be8bf197e22fba0bbc7fd1366306c4dd89812156))) (q (q (ReplayFast.packedGroup 6 0x1fbc32286470c962bac59b92ab17aa2c54407843d06223054782877f108a276447e89e51d2530563ad87950e7a09ac2cb930507952f5631291c9105a164c12c92230ac2181c1f382df05a61f4a4b4d2a70b99136e2e681ef124e2d445ad867b00561b7c5ea87ef20123054319862510663ee43a28ba512d22c5426d8e938e1e2b4a26dc31116b62d8c3bf880b0cf62a6450e890512e2306c4bd8be711ce211426d8d190e5216742cd844d0aca39b271fc6330c8a06cc59b84af0b2e10dc8a24969826a183c2bd89689a770664749496992d20f8260ac6290b991f16187880b0cf6077c1b18d551d0225f2314c62510661f143148ba497ab2c9c31287ef10662bac3e2875b174a3c14405877f0c5218cc32286470c962cdc9558597173a2c5421e831122892e76722813510a70b741f046298c4a30522e6c1ef124e2d440158e1d16de2f54314864b0c8e4aac3228b3710062d6c33d870f0b2a2b4c2e68b630e8e214c58a8d3b173a3d8a69dc3e90c26188c4138421138a165c5758c978622239a429c77f05fa19ec36f8411239a103c4b4927f15d624144b8897b17ce3464394872b03fe147413582e70f7609642b045cd8b2a192c32392ab0b9a1e5466788530c4e3d8a314cbd5124e00ac70e81ef16a22dbc5ad86df0e1e2b4c75b8b630e8e325c3148d17973a30ca64bc3e90822103c9768aeb036a077c4828ab912f2030c1bd8c96999f0bf43ca912497ab249c5b78803005638740f78b5116b61b7c71f8b630e8e2f5432286470c964aac38782fd15a6345c58a8ecf08be12ac1af8389199d345e322864712d22e742574bd5924e00ac70e859503de2dbc71f8b5117aa2c5436f870f0c52200c767866f0e1e2b4c5a88b630e8e2d6c93f8303173a12cc68b835f199f2bac1fb89e88c532c54569859516de2d8c3a38b5b0cee45c40d68049157218a485f8cce97ab1654337870f15a62dbc5b1874716b61b7c93f8d3b166e30cc0da81ad15723fb41ef927b04f60aa412c8bd49fdb10dc22b8b0106de355410480db1306243c1a74d3ba4fe189c3878ad30b2a2d6c36f867722e206b469d8aeb120a25c44bd8d4f09b534ee38780491fda0ab493d82b720e2127469d4fed84b23b8428984f317ca0f649554e3f924e2dbc401802b1c3a07bc5a88b5b0cf617347f686450c8e192c59b92ab0b2e0bf43ca91250e1e12cc2578f7315a60d7c21b845f162a2c0418b8e3ea0cf241c1a44fed8056249c70e8eb78b9a3adc3c98795255606b46194fb98eb6409c83388330c1e3c74850939d084e4d42493cfb91fda249c32290932356289c8dec5cb036a3d728d5c9271f72424c41987c522c32e94853c1b30cf1424e7f686450056420642c93da9f733ee47f650678eb614cc9135005913e289a7f6ccc7124f18944938fb98056215432292f69ee7473422c84ae9d0325cc47d8e8112653bc600c80ce9ddf0e740f8825e924f189401588551c3a16548b889269daf23747c24daf901636ba73dd1c9106500461c890b9148a0042730c3eb06f2123a707cb0906222b7a6c8c1510585354656d8f2515b9107e180841e9a870c141ce84210955107e1ce841f095500ae387802a859b428c166883e9a77033c19f43f98ea60fe46e04c41813e084260ac67502b6183213ed02704fa00525d1c01d241d09f63ca913483cf079c13e82ba93570ea44d2c1b5096522b629d89d491372c3c46c8b20910714cc82845c782d601a22dcc53b204e36a4264423382d60cfa0bbc77d17dd00ae0f7817716b62d4456982330e8a00ac3ad8b6310161dfc2dc883d13b225d448285c68b73508c015429b826a1832015c17703de2d4436f85e716de00ac0bb829b16de07bc11987bb0e8a2d445ad875f176a1d742dc8b1522a22c9c93f91608c532bac1fb90668b73050c5698b6f0c662c5454c8a1d1d6e2c9c48190831106271430f8c1b175e269214dc17716de07bc5a886df0bce00ac0bb82330ebe2ed43ae81ef16b62d44569829b026a1b7c93f92870c8a18a42dc8aeb03be2dbc5938903275a3d345d14629a09e4a8214dc633250d08ce0bb81ef04660a6c314942316c6202c5698b1516a2226c59387ef1dae4aa2314c17716b60a6c5b1877f101608cc12c8ad30dbe18a46a1883d04122764580807d115a2d6c2ca87ef254e192c32389ab286522b620a944e8c5318cc9538232853708cc12c86290536289ca27429b82ee07bc119942315a62d44593829b162a226e62085c78fde2baa14dc1ef02ee08cc12c8629102e0ef43f78aeb0b8e0a6c456819908d2409c95545c782ee08cc0f782590c521fbc57583bd102e0a6c60a88ac85372b4c7a68b5103be2c9c5ad8b0116fa0a6c104830f1b12241c1a2c8fb0b6e0cba119c17703de2d4436f85e716de0d14015c02b16b62d8c3bf8803153228742e3883d1062136a015c1ef16a22dbc5b1874715a62d6c36f8233164e226c58a802b15d64b84482402b8c66287452f8a9916b62d8c0158b010efe0e2483c897d13ae34647b99032913718cc50e8a5f15322d6c5698b6300561dfc33d83bd20f22d8c5ad8a9914be25f44eb84db24ce40cc2b58fb880571d1c401867b1aaa25f44b989c700c233f467b8d5f09a21884015423383de2d445b78b630e8e2d6c3bf915b162a08cc4828b8b17c508ce0f78b5116de18cc36f85e7077a08cc69d8b368467) (ReplayFast.packedGroup 6 0x19243148625144e2124426859323a1079e01581e70c92196468b4e93862e24ca722c79f222938f621b884e924b1e7c774450f86fa282a0f3c02b0cb24fbc0f3802b124a192480b850f0fde196436f870f1c26184c97b93d31abd079e015865903ce5062287c02b0c92143a5f8c015002e25aa287c9250e1e00ac426843708de11b423889950026005400b850e868f1b1c1a388e6924b079c01589250c921eee31287ba93530224045879d08ee213a3ddc995109221343dd879f10661fbc215860922d6259429f492583ce00ac36f93030c9219643878e130c26249478a899517e124966bf89cb10e21ff49ee89a9163e2c6c2f089249c2716549ca4d1f8f3e342e239884a97e32124426879f175711d487a46598cb221349b68ba98cb246025bbcacb163e35f457c4a97836619d2522c3a90961283e9a08fee84bb14ec12e488f8cb221220f7c0e90079079e0158791208900ae015809916d906e60b981a2813302640dc81ef00561c4c5b491bb03ce4d2204cc1ef00562d3c015809916d1220e68f90328c87178c5594099813200ac9a444bd95b60dfc55443bf84fe41c2179c2db039e08ba04cc02b03de1c4c0dc81e7013109564078e3c83cf0ea40238625036a33443398f510c8e192c8309261222902660158b69005602640f78d6b0c861c4c11886df0d4a2a5452d8b59164a2ba45b08379077d02660158b6901320bcc32181b900561b7c5ac8b2515d219ec1bc87fd136a26cc4388973183604e40f38765141e06c458986730c664f320f3cb25097a47244d18b1281330bcc32181b903de00ac38986df0bce2a5452d8b59164a2ba41bc87fd136a26cc438897311f6244c60d81e70132050c12a8b13101e10f41f58d39279a3164447425580c64b648ef4099964a1d9454b89a30a662c4c034827f01320aea0f3cae90dbe074c4d8825519fe2fdc589874520e22eac00f8e4503ce220c03447b796420de457242f38c4a06e204cc76701320bcc8c987410afa1eda4d1c80f087a0fac18894008c871fbc0dc44db874603340d88de6897b163c78043bf901612f46a241b9805606e45b643439cc6249a0dcc02b03de2d3c0158b59005606e45b54239842e48e20dcc8030cf608e401592af03de2da438986df03720efc3fe8f690bc60d7c3228ab7036a011c731811f023a2bfc06980ed06ce2ba426d8343107a25c44ec89d70272342a26dc64501da034c731877d0d4a136c0588b7703d221e44d189d926f10efe401867b136a26cc4b98c1b027220f4a1588410efa10dc7b48a450c860e441df9378948b1df43228643077e4de42e98a45217201021dfcc651752007a0dcc02b0cf608e495781ef16d21c4c36f8633077e1ff42ee8f690bc60d7c55b81b5008e398c668811f15fe034c076836715d206e41a1897102722fc44ec89d71a1721e403e90790d862d8427086430a2602c45bb858903d2384c9024bf195fe18cc52d8a950bce2fbc9dc84370306113c20784a9112e0bfc17c856324fe4dac9024343983625ec5f78343214506e636f85e3156e1ff41af8047036a047c7b48e6315fe0d9c574863319a203b40698a5b14322a54401867b0bce1df435287890f164ef40be84db01622ddc0dc81e9120e268c4e3891312ba2c4c1fc8d97062e0fec685893289b74ac432143bf8056286454a867b04724abc0f78b690e261b7c2f389b5137626cc1df89731302306c5cf8b61027242ac5f884db0fe531361b38d0697e326cc60d8bf089b71df43c4883b1ed218cc52d8a950bce16f4321889702de060426d8b77156e0dcc85f8afe96ef0e740da804723d2334408f8aff01d202c40f489a316264afc8a58c4d03fe4eaa4d1cbf30a724fd226dc18126920e740da804723d2334408f8aff016239541a781e9162607fc13cc28703a108e60158b6925b209e40158b691ed21b7c01589a316d2184c7b492af16d2136c3fe85e316ee4e4411c8e63192b0de455244db936a271c88c936684f3136c01581ef16d21c4c2ee8b3510ea43c44d185d50ba6189c93f8a1b0a1213bc0f886110cee14fc0c481b7222a03a413c49a38cde14242e944db805607bc5b484db0e2521d6311935889b717742f18b350ba61754284866f0cee2adc311927f0746042c827924e805700ac9c984da8b9b39f4929886089b700ac26d8b710b7316542f1940889b74a9c01581ef16aa17344e584db10ea2dcc70e83e91a222d9c5b885b913460ae494349a396e60fa46888b6720f62f244d18ffd04f916e65b983e91a222d9c309816d104a2ed42dc8e93209e15448288c9513453a4e3ee86df15de4ea43fe89b511f60cac0ef870f15ad136e26d887583de00ac5aa8b73165638742e689cb1632420c6db8b5f10ea2dc25eac005063a06f41e583d1087604aa43acb2b0e1e2b5c96989b3173e35f45828875124f177459d48b989ca22e226dc1ef005617344e584db17aa07bc01589270dbe1c3c2d9929e97ab2f2483d89a3050e36b41f28191026a2ed413e44db96e638745958613124e236426d8b188b9b38740f7802b16aa17345b849279c3a249c5b8496984fe0f9226dc62724fe2ed426d827f0f261e54910813b07c9249e5b98b55251e36dc41089cb0b9b21c438792d289b709fc2dc8e9b20e2268a015c92700562d6c0f78b510b9a25a426d8bd5144e20bc32291bc97ab18cc1f4867b164e)) (q (ReplayFast.packedGroup 6 0x184c5d5512b875e20027c9c43d25c10e3e93b836b1549033e09c80cf16ba2d4c33d838f0ba613847c981e70fd6200455d81bf072a0eac0618b0315aa4dc45fcc6e317f13e4e2ea813916d63ca62ca935910010e3e067838f225e2daa1c7c0cf02720e3c5b589d3900244ac7c9438f9f36033e09c927d019e174c270838f03ce1fac400839507562d645a78ad10dc6274a1c7d27d1626033c2ea927d027220043f590ef071e4b949918dfd1ca218343098f28819f49f45a7927d162649f40678b5883cf0eb440040cf819e04e40f3896b872a20020f3c67b1012033c93e813910020d7c1d083ab19464ad457487e5184e282c56840cfa4fa2d3c93e8b1324fa2d644b580cf24fa04e440083af074e079a067d27d019e2d62970c3f106223fba68ac31706d63452067c96b019d0e3e1cc838f264525ae93e813910021fac1cc896a819f49f459a80cf06be19ec404927d26820e9497053418b2e20249a08ca311ce23e40df832d01862ada93ed12f019e04e493e85d50b2a4d6689586770cde059c0c481b6a6172cc4954c5df156549f606792a9073604e493e8f92a60f177c55453058f3e257a96cd2d9165d4aa60678139255244ae2ca8c330cde044c89552a982724aa47c9c5950cee19bc0b3927f036e02240438f930fae1f543af87b8a5533744424879f253f44f423b527d9ba232ac424899508e611d481b527786c20d945554d7d862e3e646be50378026005c88d929f00ca154481b4f2999462ba457f8ab726960fdc1b28f28a22f39442ea50d991e20a727f7c37701863c9e793829c9f734c146cb4eab862e24cc4838d349d270d8461b4d298b2e3c94625c25513ad2eae4898eaa819f04e440040b3816605740674a3d8dc641ba3e2c67b0dc64c1a2abc6e30f8908562af85570fad079e5688b1316b22d3c5748b25187649f209cc1e70fce3fbc5ac81e70fd204e410a8a3d02723fbc5b58b4f03ce1c4436f867b162620246948e92947b04e40f392771fde334c10a88490e2228f458b8b5315aa2bb45948bab20821e9c9644a3d969e25ae33d8b13256a2b445748b2510120c4486c4509802625aa10ac5d5222e174a09cc1e70e2249dc7f786df264604e410a85d309c2142433b81b513a72d3c33d930a842b04e493b8ca303ce3fbc0df8b1316da4ad45688b4f15fe19ec1b1820908920954833413983ce3fbc93b9323072a04e42e990f118d213bc07a80f7042a117c625413983ce3fbc93b932313a6184c09c8b6a93a70e5443a89d300c619bc339860d0b123ee450d845f06ad04e60f381bf1fde49dc991839514aa2c4c1fb8311256a2d3c33d88bb255225dc09c8a3ca5534b2495489c5104d28f643a89d3256a2b445a7867b0fca23c461389cb1e62209c55b8745036a4eec33b858914794d46170822ea66741e455d532d8abe1dea985cad1169e2bfc55b8ae9260f077c0618bf8a40b2cec2ef8abc947b28f417a92cf096128f69968a3d240a1cf40d682ab09654bb69c48b549f1b14cc31186089d272b4457f8e931f192fc60098bf0a5c32b4457f8e93164a241c6be490992120d3a96cc5df15614b2e18893f0a4ef1fac0f3515b90ae456a929cb3b0efe2cca926c311037d42fe8be8aeea05b4a745aa4fef8e16079a314c18b0ced079e0158629205a079a5d4c2af056a12ba0f3c02b03ce18a45d4924d268e42fc6e84ba98c5232ac015462997523fbc31492769fdf2ea4015870f21f51eee3f78ae88c5300ac5d486290f752ea601581e71fde2ea432c92f710b6177468b8b1a97533fbc0158ba91ed13fbe9818b631fde2da2838c36315d53fbe3878ad30056196459b8b5b0d062dbc58a86df0b2e1c045a890710efa1e747f78b01062e21ba838c7470d062a6450e9071109e2c0421b831704123eec45d890712fa25dc1a8926718fe2fdc06f80dd03ae3e725d4d2531091079e5d481e716d14afe48a83cca563119423392aa9d333a6459b52a996b24ad45b0923915d14a8656e807b15554a7e2be853ea4fb2c9457f8d7d15a143ee42486250c1215f487d884ca4f7022498552778fda1c4a816c6250ce621243d387a91f7218325ffc48f09220afc0b88bfe8a8f151c816526186f22c9292dcb2507d62ba2929d19121f6315a926c7a70a72483e9079247a4fe182291ed27f19b2182291cc6831d3546462c091909a4302d469086110aa2183290eca7b0815483e29c89d4975300ac0f3920f17523da2907c84900552ea65d4884c975721341728baaa3c748f423a920497530b945d485d517ca464488a443194260aac21851d18316065408e51bda49a17528d5c39d03d20cfa8c0c67b169d3a4e95a8e9315fd2f062998bc0a24b0bfc25450bf88ca119c850c0172409424e4049246a0f3177c59c50719d9e212a774cee916b53fbe7f6884d08ea4aaa7f6c47310993ee60c3815b26a1079e38081e69e2b15443084f0190124ff275bc6031f11079e0158649005621340f3802b1e0211bc2388eb69e03079c0158f011adb24944ca8d6d1eb24aaa780c02b1e02192478a4f518eb64b3a78ac02b19561eea780c1e700563c040158f1503ce119c2328eb69e2b079c5b78b1516b62d4433d802b164e192432c8b370b2e21341f88809086e3b3c580831711e224544e58ea89e0321349208d6c9dd335f45804ecf88ea11cc75bc99525553a6e4098c968c53) (ReplayFast.packedGroup 6 0x4b9c23880170a114ace237847121c1460629d84c8a1b311bc23890a09f1f50344784e3f89c2144271ac803061e110c1b090d8982b12cc16b84ac975720244078b7289cf203c18b8e34826709a413282d5045d026609989ff16b62c5432586470c924aac5b880991756139c33d868316a22d8c5b488d185fa1d643ca87ce89cf19245b8880f01320c4459b8b5b1d3226344e584e716d219245b8864b0c8e4aac17e85951b3a1f5c3be8ba5105a38fa273c64916e2192c32392ab0c662dbc5b483f70b2e0954188880f11ce23e44eb897d057a297c54c8a1d05fa16546ce87d70efa1e543a2884516c6209c39584490c3e188413682711112393446884e70c0a16d43658331046e08425d5c9ff02661924325864725562c5459b859716b618cc5d5867b0d0a1a1c5a887ed16e22c9c21e83eb0622297c54c8a1d16de387489b8bb31e4a152c31089d913ae23f44e389131e162f525d5cb71164e10f41f5880f062209544eb8f25108a38743bf8b69182a2d8a507c397247527fe0998a0f13fe2c3c33d8baa93ff191c4ff93010cf63b7479549ff8fce1f843ec86490c8e192c31989ff14222a3c8718b5f16422d7415e93b5176644dc42b88410c3e18844eb89c712263c2c780888911ca3b9a4ffc6490c8e192c4ff87e9230127fe341867b0e16200495987e906be19ec3f08b53163e2a2c5278a0d1f263e3c4ff887926cf017c7e652b3a4422d545b387591989283e09986490c66283c5988b0f16be165c12a89d725664c065988b5922524aa2959cb211e4a215c3f38b5ca1f31c348954a0f82661924323864b141e2c24959895f21f23b7458950f996321f9c5898b07162e4b441918cc50e161d144008be3139623c4651839b260d283e3f381330c92191c3258633141e43e476e8b6aa1f3192c32386490c66283c87c880906222cd42cb88e711f225c41fb915f0dbe1c143888ad1169e077c35085b70661457e0f39300a1f3283c76ed1290e1616546d28d2980924172507c311141e2a0c59d8a05148e2c6c59c880f176610f41f588570c3e188479289d913ae23f447889c7122616742cd85af1e160f2c1988885037a219a507c597141e4b946948edd16522dcc5a9880f087a09544eb88450efa4a942ca93669dbb3b7442b8ec69d9f1fa49bd4d29a5ca165c1888ecf1a522ca45b9880f11ce23e487c4d298b2e0c441fb88091a52239c47c915f10ae1c2c6628dfd10021d14562835f1381457e59589e51bfa2b5a767d2e50b2e0c447678b2916e62aec1f5880f189e3d7a767c59706220fdc40488e711f23b3c42b8aab0186457c1964ecf96563d7c55e4d29a442215c8704a0f8b2e0c441918d291012239c49989c513ae283c9d287451d9e3316385859519894dee58f8f5f15614d0e58890fd12bd4a9e4828ad0a1fb119487e5129875a3b2a767cb6d18964f32709c5af065937ae3f38b169a931d649674d2996522ce46948b7297571fa458641338266033c5d54d17931e22ea5d5cd1716d12e8e4eb8d38826704cc06792a716d123260d586728267033c5ad88c90d062d8c0998e1d19564d1a099c0cf02662da24d1c4dd00d104ce0678b5b11921a0c5b1867b16a21a1c3428b6f162a2c9c1f5831114be2a6450e8759195604cc5b889a311fa2e8c30f862117a92e8e21e914f1a924d0a099c759019e2c546558b71087a2024188828f24fe2e8c5d58f8d0c1a48f43be806904fa04cc39e4db58b2a37aa5eac881110a218446380bd065a0cc41ba81e49193033c58a8b6f10122c9c1f58311166e165c5ad8a99143a04e42f388e70fca22ec4e288f911ee26047af8ab91192208c46c90950a9616d4196833106be0dd40e982a115a621ac4428047116a231c1328bd503fe079434c8b690d8e16546da48c986222dbc40485970fca23dc48788e711f22c9c1f58b5b0bce38749a38e131d9e2c045bf8ee908722a146898d89041a3c0464d829303ca232474b88b51df13b3e767884c9c270c441f58f5f15721a344f28ad3008e165470985192252146a9bac43b2629321e2c88c869fdf10047f74b9b90ae2e6a755c80f1d554d0e1919342a6cf1d649d84bbf861e2efa4aec85512b926f642b89bc815f0c5405742498832092286ec7a110921924329884b033231b436e90dd05ba1d0c96785531bf149e61a580df01ba49e25cdc8031735396e4088e5a9f1f200c7c74e8b906a3a2a02fc03700bd3a460498e90a6870c449a14d7f9c0a35fa48dc6e312353b663f78ed8a43b27f490e496f812625ba481c85712054b6e27e85d28d5b11643565151810e4b6a8a7c85727c52ece42b914e8e6f1cdc5d9513790ae4542855c857226d18ae37090aa840f1b8c103429b8c560a6a933c68324cd34c64028d30a3d30e348f450c78622431a689c30f1a2502be2ce80ae9ddf0bfc7774133826a04ca8e9c31123a5326e4048c9aa48b193c92251278b2a449a2a1c3bd27150e3e241838e88a7150c2294b7f86462dfa932c64f24c914de04585369fd7150c7f552d1906a4b427fcc2b91ff143ae1d490eaa6c7024404984948f071e0c10792b6a04f1d6481353598baa50c42e940cf8fce033a9a0c32d1d3623e2067c7e9019d2efe0618365177d4b863bf8fbb13ae35325d5c3f117553e3e21e885707e224b44e589d9091e420c41f82e90e8a3e3a93ec3a710012eae69c93e313ae)))) (q (q (q (ReplayFast.packedGroup 6 0x5c3d28a2a877f1f9c943806325ca09fc8c09453010245ac21b83bf1d6f184c1f48a130efa2dac8548b6c97e304f45f88bc89bf71b443e84d6580ca37ea6b0c27b07c934ce2bc900697e33c546994b9d8ffe31b45f286d497230b943da403f807e010436c4a758c12183409d87ff09960102518c4fb172127fe00b80152049274e91985d293631614a08499d95c60c3c57c4937a462508c7e98017002a010449b49858db21b4c17187b492cb31943d28014926f48b451848758daa08940e7941d23451ffe36c90e70da50cde2be85790da5033e36a85810db1003600686590c9237440678faf08de11c43f381bf0fd61fa47cd860126fa2654655840125ce358400b8bf10026438c19b899d061e0d8487c8747138224da300c00d0fd21fac3f38649019e3744238884917ca1df4236846f1f5e196443a90d90b121e9c2be866f0cee1dcc308927f027a0f6c93883d728924ae418682bb03a607e400e84df0a221b7c9648d6b169e1a7c4b88b5915a23e1c57f433788e211bc21b8a752566358487a920928b2261212dc46f25ce4922006c7f5037e00344ff8645019d00363f487eb0fce096c32285d5001a1804878912f10ea445422c83368c03096c32285d50fd218043858f288c03096c32290f10baa003488a87ff0ba613bc3f487eb037e1f9c9728601086e318c82d91df250e4d94515806327764eba300caff25ca19142ea800d222a48c48d690250f5e4a8c6b582810c02085c9968b6d27c62c92006c13b032a00323ffc7eb0fce4d6497780f70d564f3c4e4944f07bd096e12d89650c8e192c76e90a1173a34a43ff86ad239a188c9a7496584b61fa43f587e7225e21d419b845b08b242842c493130ced0cde8e6800d24620cdc1ef813b026a1ebc3b989b0866f477c19b425b8fd21fac3f3896513a6191c3258d650e161654400905d2116096c1d881131ec63adc93f425b8e16422c9c7825a9acb274c32389650e16165440091dd20b92fae6b28bea93a725943f489d29f4b163433b4c2b8b1a19ba4e9c70b13a52fae88a8c2a92cb1fa40df87e712ca18cc5f592c925464b945b58b6d2856275c4e3904c9acb0e648844beb8fd2192c3f3864721421fac80e828517d6444ca2d8c63278d2fae1ef83e7026a180c30393bb20d525963f387e9037e3ff44b28aff061e2db46b592a325ca2cd42cb88f127f2276494c49659ffa1f9c97287e90fd63e946b28ffd0f5e003491889650fce4b945b68b6b25461f9c3f492c9037e2fac3098821139625d45a792a716b12fae35286090a3a2d3c5928beb16c125961cc92f322a242e44b2801e9ffb1fa43f587e7266e477c8d68ffd28b60b949e3c77b057228ac9d7c73710a546b68ef800d246204d48d69433277616149d7801ea3bf019c31191dea573011c1d792b8a66f1f9c3f492e50fd63d6c9fb8437278e4a2429c862324fe28ac9b2877d0e8a4cda9fbc7e71aca1fac006813527624fdc94485390c4649fc8d693bb26dd4fde8508285220e0f7c8739450a03b11a4883828521ce323c1ae8355073629427d2c43720b5180630083df07ce0ac480e4d299bca079c6944b9d8b1e19ac8e682f5173a01a24d8c9b100d24b5c7d2801f12ca428253cc5df1669096e3858dfd04b629e43ea87d705be4ef67d093bca117318c845847ea71f1c2c6fe825b14f21e543ea51138c4614cc9fb8c63222611fa835d06b04ba4e3a91ec6830e553ff623f864b02763ff4a17923ca8b74b3c9b2847f24fe192c8ef545988022efa82dcb6d25921a9482d8b6aa66f416c5b64e33861e38ca4b2c58909da259499b5457963651562ef8aaaa8a7192ca115451a462022ca19808325d2513e4e49393a7261612a26c58d0c8e1f54181849f24fe19d2a22cdc30ee9510e4018841195a3702a20d04b07cd421670c942508864212854c80321514dae18382a705620f7a910d27f26d543862cb8933120e3f341a680db1555422e16b87d494f3438487a9209244229e44c2908b14e90bd617a8f72a86f09fc3b0874098570e646158c6d06ad50d647c8a84995f200c65750c5861e4312a19c53b20f649fc7fc936ea0b7200c41f89d7138e416aa18d019092150be9b2827f1ff20f9265acb250d4a32d2a16c30f06c23cbaa11d181027648c49ff8080a303021c04491809acb04ec2358f8924fe3592a10c2e30e85505650a8a5715262ec2a06ca0d149e2a2c5d8540986ca01eaa00c2fb27fb0874133485390a60f929fac7d70f9a0b6418353dd8e8e2b9a977c39925de4f7488490f127e303dc88a53e3861e10042218361186e271c47d89331c2620929eec5d525df0e6488492ee86770ceca028840a7a70c3c7f753b3869639549d951218c22448430653b18732368a888c6a52762276403e911116b14bbe32b865b25dd44262349108a6534ca468e4d0786c2341a9d8d3b1280a4ec46d79424a78f11a423590a0a7870ad40fe53bd87be4eee15c843497bb0ae45ee4cc181de33024acc959107d3cbe7978824a65b2dcc952932ca7730c6c43353b18d4a210a996cb5d16522d4c5b98ad51a8e2c0a5e0cbc100d12f763bd932d17b91c1638288009ac3323488a8d6114f14df66ba899525664df487053a59f120a2a9cac4e528294e4e09a83e6a6cf0c3c1b093671c694e4632f938b88e221329c4c30f11e14df632f884ca60321dc249450988de) (ReplayFast.packedGroup 6 0x10dc754523ba6a6315a09cc6491a66491c09c8f690f3e213c16b8d9c911f48ec5b78b6b0f3e223c97b52478f5a212291dc649208a45443d690fa9a671924699511b81a631a26b8c1a91489197e32f8d70928f1bf44a3413f8026448488d8013027e14fa409cb13169e4ad45b088130cfa345c3944bc596362c8c5e2867d1f3148c63c88b68a4431db43e84c178dda1b4a2bcc195032215e460b49ff802627fa907c12b037a0f42901c05d158548060e7822aa3bf082412251ada1d6072c11751a5a77e2bfa8d1c2a905153e1e0758f86a30317745234efd9dfa2be2067c21b019d40a65b49029169d45d64e389131d530fc4754515f89de174a5bdc36d16f545463cf884887db0fb45d749658dfa2592889c35f247638aa887c4ab0962473421082b902ca10ca871cb071d362b72870ce9b13653ef637f8fbca1b346e43fe509f844246922bcc5790c21098e0238262a0d70e5c0239400813729cc04d8a6ea0b70ddc8634b7796ee2c32826c04720b940a63738ad0876b0ed4130502596fe2de4575501da73645d45525007a4c22ba26d8c1f304c115e62bc84cb22411cbe1d48db0827f01942978081027d1cb6396872e9ffb2d9433e8b529f6711948144f87871a0d5a794d20116413c5618081f104d13ade1c28ab69b774a0497d4d3388de2132698c30104d20adc3e84ce996a62bb46938ad4991f2a442ea472d8fb21cb2125c2ff0952092c15d4bf196c62d443a38b6e97bb13c42884a91a81614fc8908065143529d68878b5894631004a1649b1a7d62c3a32ec65d18e5261632f8f5892cb1e947d9494784420e6449bd0ed1b351ed63d287428c0f2c4c7128afe815f00fc9c8803f001a02bc37a8d75132a1e5c8d1452597e22b8a12dc46f239d02be01f800d0c923744639825a807f02bc325803e8937021c377422599d2005201fc03f001a089437a80af07ae149400a849a8a4b1e6c17e8cdd1b8e19ac7b94225815e192c112450790062a4441e4327854e0a2a112c225015e003437d8647173a1ffc4b286470a4a126a112c7e7001a1bec00680af07ae2e7498f83bf07b61ffc01f87eb064e504411283e707be1fa43018607239a1dcc9e183ab0a0e099a193c00d015e0f5c5ce931f077e323c3ff923322be00fe057800d064e1bd41eb803f19d2192c00a403f801a02bc19386f507ae00fc3c78e870c961ed243acb2908862c0a3dacb9d0a4a468a01fc00d015e0c9c01f8087126d00fe37a87eb07ae1f9c5ce87b5007e004c1df8c8e8f6b1bd41eb8b9d002e1e6c1df83db0fd24ef43e743d78afe160c36943278fce0c9c057800d0fd60f5c3f486fb128e021c09d819927fe1ed443a4947973a0054a088281128e4e4c4d849479fa61e9414287430c0e2f7442943d7801a1bec1eb493782760664377d3a507cd0f5e0068327015e192c3ff8b9d093614943f483d68a4b1e941428743191e14ec020449b8c964b14009803e87af003419380af0c962e74322931f077e323c1eb8c1f213e4e5a1ebd2a3015e4b9431983d716d636ec97d43db85b20b5436a43d7a40627121dfc2db05be1b52193c647015f00341df80af0dea1e642c683370faa1f341599246861b2b8c5978af91bd22ac212cc113009102be00686fb04b200341df87e714ea02bc3f48773019e0cdc0e581cf0c12188c93f91cd25ae126c15d4259801a1bec00683bf015e1fa43f58a750fce033c19b81ff044e182430992e525924a8c5b58821139621e49fc8936815f00341df8a7501161f9c057830d0dde1dcc12c8a31280e04f4918861108ae15f4699430d801a0cdc308813d010a13ec369857703f3079c28c8de5009102be4c287e725ca00341df87eb14ea4a8c2b1808b01120ef42f380cf066e1824308861324fe048409e828f010a274c25a84fb099a1b4c267877d0aee0c9c1eb830d045606fc3f48b6b25921dcc0fc8821057614644e589d107b647741ab8b2501a6100405743d78da61df41478613044203f411084cf03fe4a8c0df87e90a324ae4292933308024bc45958b1b16462bcc33e830f24ee4382193c6d30efa133c09092e50fd64a8c1de83e907ae06fc3f492c90a321494024822b16d60e6c41283571396274406980af815e2db48548b25129e4ad42dd8447088a2d3c0128f77064e19f452b8a93171d0c9e4ba86a3064e23c2292d2c925ca4a8c1108047266620944e589cd138a25d447e898f18364ab45f88bed0cfa34c435181d9240a42a474582c9030609cc47288df128e14940278eb714862e3275bc443088e28ec03c4bf1933a4dea53ac5390f46483a1dfc00d077e1bd475b8a75003a33a400a813b224129d600683bf0dea3adc5f8803f244229d478a84c91ace132c8934f158dea021c13b8b9d07bd29d600683bf0dea3adc5f88a75007e48841588ff91dbb16543eb4eb78f1e4a1c515c27f0ebe1cf249bc93715d126c60e581cd0daa2e441ef493795fe362459243bf926e0efc00686fb003a448409d8015050250443f487eb0fce2e741ef89b1056a37140fe49b1803a359429f86090c22189c09d89b0926f24dc4c2c6fb001924de1df800d130a2fc42788040877f003437d83bf050e1f9c006928700c624dc21b8b9d08b604ec972860d1d6e0f9249bd423126e0adca0843bf801a1bec3f3800d23be4a1c515945308b60efa515cb9d246224dc01f87630a76)) (q (ReplayFast.packedGroup 6 0x43ee82e80891c4206de337867702ce06da879c5810a311e0629087810e51311662287fca1bf2a1c09c8a9ea18f201c582813915ed0fb61f783eca15b37e439d5077a34e44527dbc4c71f6d3ace75981390679416657990591605419e2cb8eaaa06f0f941ef819118c53ac621b83df0a8528e658d85971471150e7588543224540865838857162d386670c8b029b6f36dc5b9500b967a2d1c3a38b409fdb164c9fa4fe795ee110c58e4fb58c2e2ca266ec5431c490f6e1ed8cdc87bb10641ee4f278d4608dc1a74eef8c9e19ba754c21d215937ee86393a3201537de7c4910507c136564018d5b104a15140a491b69ae32cac5778b05212e2dca668cd95224620fa646c80b101a2d0225bc4b709d11646739835906ae19443268c6c8a8323ec4998f7106660c5428bc86107fe2202286cfb50d121d52280cf7106261d54266c68b12650aa62d3889084bf1004793424b866e14fa11cc48f09220bac98841fb9d6a5082099cc7b170611845f2410b89e2136428a40fd808e0ea4810830524ba43ac64681a901fa0adc15482b523a2092a07ec04701620c141d4925d21d6086c07e81a900d235c4259819502d2045207ec06500ce16440fd84dd0eea37ec28a40e58752011c8d68266816302c40238cd081631fbc058810b0a0203b407480e501fa1c4401584cd028203bc1d48047026608e417c82e104be3bbc0f48069007a135c29893768473445424084f3081e0f9413f828700d200f426b8df68267119487b9114821702c407e80e50a021c2407680e90e1e0ea40238773021600f409981e90a1a14142178239222a43dc3d78fe68217133428080ef01ca03f4388802b008e0074277810b0a26135c210806903e23bbc8fb822e899b0ea406681af1bcd042e28684cd0a9a15c42a040b18a0203b407483a9008e02c409984ef0a2649541d4810b1bce06bc6e8410b875203340859036826700f40f48239222a13cc289857521e102c60da850101fa1c2428280ed0752011c6f380cd206e135c05881e9047244543268132805704e4015450181fa1c44387928a867b16642cb8b2c8267163c2898cdf0ce103f6072804701fa022407687f1026600742804133875203f40d48de701ca03ac023833d026503f61d480fd09db06d46f340fd81ca0ea402380cb019a042c6b680b11d52145c27684ef222a03f417c93fc9adb00740f487f1198600546b684f321e53aa605884d7084201a417f8fec81cb0ea402386ff2042039488a84f51d521464065857718f631c407e40e58dfe0ea4023915301ca06540d480811bce13c406685190a2e155481bc421224a01a2810c21f05f2099a2c3c4f50b0e14527f6cf1b04ce12a41a9822e9e37022c04382f904ce31b42544ea98752011c6f385190a2e06bc2aa8dd18842493c0344d6d807a03f410cc1e90432099269acd9b044243b2689c5770b0619da659c323037d2f6e18382d305ae0f7a5e2c36904122f6c02e4a458b322d224c2c80107320eac4c2803f1d622cac1d28aef160a0ebc55e8b1907d62efc5228b3a930b0e945778399160a0c3c1d78abd07562cac5a485990fce2dcc8bd84011ebe481447c898511cd29165778b05061e2cac55e803f16320fac7af88f9173e446c68949858fd22d5433d867d16be2d9c4b292651729204e20084431f8e0a7481089d08cbf0ddc2218d350cbb21e414e46599616430c5704649888641dc51a4175886e06d4522417382ea05cc1a5413f9016351209cc649027200346e88c25248e19748f181390fd2192409c800d184a04fc32f8659256a3744057924708ee43743f38b1310921df498192c916c22c9457f8b4f07e20c5c33e881311e214744e592c10c26209a09fc1390c92003432e924721ba02bc4c2813e94732bcc58f8aab062e2f1232fc1390c9200343f38c2516d504e632f8649027248c4424436b86d62ae232fc1390c9243fc09c86490cbe32ac7b449958ebe28e43e7465f8c92315c91d89ff032a31a214dc7f114e504e609c829b132a2da22bccfbb20cd05160b881451e3504e614d81390c924aac32f857918ad197e14d8fed0cbe35b4593465f9fda0a6c09c92ab27222c5432f8b01062e32cc59b859716c63aa45ad8b6f1f76241c3248d15157206ac6194fed85362da2754c29b0c92437c424429b8c923fb414d8ea923222122754cea9053704e4324829b18ae15e44ff429b82720a6c2ee9036a08b2aa48628adaa06f48247f18b1a85370a6c7f681390c92411487d865f206e212287dc649102e216c87d93030bba2c2457a83f1062e10e4890836d10b624ac2489151833a30ca890c64922e904fe324813ea1f71ecc42450458c9221243cb8f689fdb4e447f6936d18ad3fb609c939126423aa64ca8f689c0b1d343a788849a672b141c38aaa97b32c941b68afe8537192414d8c570af24db214dd2f7196604e43248d33053643ec7df813f802e005409f429b996619244268625208a2f643d9801705362e9496e91209a6732cc324865d184a42825ecc6490c4a2f648224cb38c922134312916a911f32cc1a441398c9204e48a88b68827304e4324923b111e216c6998cd727b534ce324923b1ed1223e3249247111e1e7c822488f8c9243ec5b541398c923fb4923923b111e34cc702813916c62cdc5ad8b01162a165c341831711ce23c44e2891516d21e7c66b884f164e) (ReplayFast.packedGroup 6 0x2de05b8080a4834904a05d3af109941168228af0a813212c0cc8848a67f119c257530982c20f82078cb1906222bba01ec0f10079475e8eb8b11102a2d025bbc449261126c665188fd16ee26c2829cb1f161a4e0c99f83f120a5501e2338012a77f347c9df53fd85fa119425853f7900e271c49888250bf20fa409083e2a7d72b3c3a38aca8f1b2afc1bf8e2b1c520d7c3fc878c8b4712a42d191eda3de0d523c6cad1154606d49e3916328961e328b1d16317711e3655181b524be1e34009858d278e184c55f8ad523da12b421b846308ae2b5c56192d11a5e271460d88410c6645c28f6cad5154606d492f878d002616349e3861307d23fe48f6843708c6125c56b87d30efa42a28f6c16d154606d48f684b08f1b2a8c9e381b508c203ac3c684ad096205b48f6c2b123da10ca9e3c1b51ec5458e21291628f1b06d4230878d0c5a164c83e8674a4bf0bf492f53bf99a63f8c9df45178d0e24cc0e286c6804300841fe85170665245e1e989170bf9264647a89908847108c41953bf8ca6004a9dec2af060d4ebe32993ae861312b425982d706114ebe32a8012922f23d448b53a58afe4e8e0cb8012926f088437c8936a46b0e5c91a4f1d8f261e540094cd999b23c721ffc3fd065e0084199831507fe3eaa2a0c37503be1b8c33d897311f6241435083fd065e152426887dd0fc615029c9c18b03120d727b3cf6710414e4630b8b42a4630224918405b86c6016a1dac70f0769016e187890500b62f0a9c7c3171f3238929c2c73d0afa1d029bec73d0e86154c29e4e339c6632929bdc849109635d49bbc199002542262009088a6db0e4463e49eb88d227aa23ec089011611f20c8c3e507be064423f536588e211bc00952fb861e50225e4d07b17920202966cdb91bed486e76592e4a37f0a1c1f251bb8f16112c41f4f559bf21cfa737c6851cdd382623384650025126624c920a9b572dbc5b88b27229e2c525c8cab70bc22cd22bac4fd224508ae2eb916b0ba503e60c48670816b172c9b285d70ba618cc0cb86450c9a193c05a801301f21ffc78c86df0dee1df43d28b91183e0d7c1c48b692376178c55e8aaf101a351205ad3650b96174c2eb81971eaa2da49b686ff00924d942e585d30bae065c00d8f550aea36ac05a92af2376108c4198cdf0cce144a05ad36d0dfe172c9b285d701ea386c36f85d3032e3d542ba80b5003218cc3fe89b51366271c60d8e090456214c9c2422b802608aca0b4e098ba6175c0cb8dab07d2065c3f7917b1c12413c8df921b0e763f4c29680129c13065c31992fb2436382439e86dd259a004a97dd37925f62dca9b6d3652246172a7aac6f70ffd36ae37887fe8aeb172c9b285d70ba6065c9b680490ffe1bc42ba855d1b5515d600d819709be1fbc28987730aea486c7aa47ff87ae1ffa9b6c0190fde4db43f88772a6db172c9b285d70ba6065c90d86dd043e3382956c7a1255a43929b2c4f70b9548ce91984ff0026103c22d813707c141860cb9060a6b3116c1ef535588b6004a9a9cabd06e62c12042caff06e62ada041ce271079020604080850106004a99bc78f0eba164c3e841158df22dc49a982fb022a004c65d8926822b1e3c37c81150da9093e3ae85930f9904569a982fb06021be410d824d049e2dc43c781150e761f342a69336822b2ed43e481a70cee19e4670819702d604549a65337a66e3a1a9a9c6f90f1e36729a7d1cd08b612ba99bccd91bf14cb611086f91ee94c9e30b8b48a643185c5a2531f8f361e64009531399c2176a784cf09264e2e324d0c2091b051e3651384ac898713d47034297971a21b45d789a112ba1e320e4c807122a25844e583cd079617dc41381c90986151414b8e46a62319f433d8ab521ba2aca981cb6f0a0e2dc2979c5951ae50ed613183b4a5df0a9c18452e796120c5c57a52dd871a39927f0c6e11fc14b5e327884ea58b011c8d652c18b32447a95cc1ab0ce103a627780e8979f35545e791e2a567203c40a8b2b02722c7284fc47308ea427c00952ad9d6a1d0a955c19922154a9e38e85f68cc7198c3308012a53300d401b90b114750b4641e82d11081314e1d48c52a503004c87fc65321fd49965828a0315e90e861d08800a4c32adc6fe8ad0a4bb212c5b852559ebe4314579524f88ea004a924cb1d1592279459e4b7790f223c433d8b76a47749ec4258583109948c6045847e9ef344047bc8012a433193c91d52098e9e101c6e052058c3e1d346ad440d865e0cac0a982a30819479e3ac873ca3c70dc410490d09cdb324c3c4856b0d911b163f08313062a219c73688910f161b1279ac45706b9269e40889a690f726cc5cf820906e226ec4c086e50d8a1f841a6834902fe1a143648f3f10e6036c06e8f9d10c221ec79a51d58a9622041509088a3a30de414e51b791d2068416151ad8b2a1c3c28c4bc5860a1c3c6ce465f907e396480f425f86224752020c30f0cbd00ee2cc88e6803f110c1b0830f04bd00560ef8bc480272f7c00a80170026010401d801f232b1c2c7ca4bdfa556005400b80130bba2f7a8c9c5950a252f7e5ef9208a323018c13f91928b4316843448932a2eb4d5441e4d6d82da18c22aac55523cd03a602383a301da03a46b68040a2d717440cb87fea24b13dc37d91238ba644861eb87ff032e175a88dd1951c3d44566058ec101da4862882c9d91089))) (q (q (ReplayFast.packedGroup 6 0x1bd402491950b2a3d8c27a866f07b606344af5307a60e51c6578839b286b3b2c5895407a2522c4a8bac6330ba245d2099c6f3026636629a1c139257549a618a80bd065d1f6e3ed87df0fc63a0287fd0ff268544ae5839021163204e458587e7162e201c8778b090b3e1fac3f481bf27b22c342ef8aa922562b0c82d867b0cfa2c3c86e8b10a377309437c8c492476323a810c48320421f9c7444f659eca3c0265ac8fd1ebd08e61c082388cbb0d8432e450d900632d2001c0030a193e8e3f08fa296ef202c5bb4cdd868233727dbc01d1f6d168e3d085a2a227203c8dd4bcf8dca2f3a5bcc37721111e0634187808937444c5bc413d826e126a098c13924d102060988080826f04dc04040f581ea0202064c0c90101032e065808081a304f4040409d813a020200dc01b01a1050600d8140803300640a040fb803203ea9e9c47518d94e2e5578fcf15754d5e7da8b1ca6631ff43728ad082cb05940ad91bea55b005455b487590ea2dca126c24d15b14a4e50c8a5b152a2dac5b6801515d22adc57f919b27a62c92945c59916394a063319261a716004a90dd0fd109221343d39406a3df440c23a9280a2333714238846f25013716426884b0f524eba66cca4110412eae2218b1a94ab49fc66c47618ec21fa43ac928a8ec72eac52a8b168ec31d8c93f87610c8a18340ad867299b707ac9984bdda7fe487c5f949d589b22f722d6c7df0fb620842d6869c8e0b157c25684ab02ce0acc03445a393aa4ab2244cb6b100e446409c8b42802b37149ab80151b8a2d6407f848915fe06fc2d1870495431b8c10488d5120e25f44eb82412002081c736896e8e0b0c3c54a8a190fd21f9c5a78b6b0cf6201c2cc8617126623c488f88d513961d443a98a1f110a21fc02186011bca2b42300c20906c61b8c66d45a389122bfc0df830f002a0eb46e28b5901fe4984382880106c62d3c36f867b03be1f9c5b588070b323abc3f2881d1541122600a85a3091206fa2d1c3ad08c60d54426884b1b02160c87344899b8a00543f484890c022cd45b68ad1075a1f9c5b58b4f16b22a5452d8a19036a486c58984570b460d54258841123dd486e30b86370b3e077c37188070cf60c4412a945b0fca239c4be88f5184e25c410386050bf20fd47838cf71e5b04945d84601875a164607785908913379400acdfd1eb62c94568860115fe486c09c8b431e5a1fa45a780150c2e4a4a00acdc516b21b8c33d843709121fac4258ae90efa0052949cad10fd22d3c7ad8b250c022bfc90d81391686201c0df8ca786d2329a796cf5b15a237145ac860115fe082459287eb15d210046c4890711f63cb4542521b8fd2486a32ec65d1b11486e30093f91eb62db45688aff164a2a5452d8a19169e06fc7c7c369061e486a300cf8f15a23d6c40b8b251b8a2d6454a8a5b14320e6c3f48b4f0dc61fac574840106ea077c8668b6d252644644818601286a2d0a866d0cd08da213442586550ca6439aa1ac5991f9e185c4e58c8911fa3ddc7ef83151f5b3eb419953578c022d0a7c7c1bf15a22c4c7c78b6d0fd22d3c09c8b431eb620245928dc516b2166412f4f8f9eb62c4c9488ed1037d37166e28ecd87363b326e2cf8f16da2a5452d8a1915fe3ff4592919b0fd22d3c9ab835f075e0e9c5688ae9061e37129abcf5b15fe3ff43f48b4f1f1e466c5928b6d152a296c50c87eb10022ba437e830f06c22b4490dc1df1a413e3e7c78f5aa0b70c3c0ef88e728693abe18781df1d5d3e3e8928b3502722d0c2cf8817100e416c7fe8b250fd243745a787eb16c24b24574867d08023e3c4e591f98c2e209a82dc1391686201c40b87e90c2e4374964905b08c60e6c6c0835723f2212a82dc39b0fd22d3c5928801037e251c36f840115a23e044134ffd8df6079a755c45d0959329e200830f194d3226644832a9bc339f44994dc583be3d6c690c29d08023782647c199173928e635b800c93a704e45b6438f871e2a9c56c837715e5093656e844315dd00fe01f800d019f1bf4895403f9b8a3694006824d1b8a1bf44e9801d019e089432d8139007e323a4e9c00d0c8a31a44e9918b1a4109360068139007e1f9ca348ffd049a251c90d85431d560d7c42b8a38849b1f9c3f58ffd1b8a003437e8139007e51a42ca8801128e09343be931f19a2192c75589d70cde271c30993e09d573aac55d424d8daa09343ea4ffd801a1bf409c89849d573ff458b935716722ca47558b029b8b51c46e287e725921fac09c803f16d62ba455b80c3164a416c589547187560034a37c6fd1001371600686fd02721f9c6e292e4947328e4583546d89fa1b4aa34d46902721f9c951546b95ce202c57754698fce517a923c84d18e6491c2388012a8bf364ca2f8b64a8cf0fa41f154658d6e1df478e8d6b10dd518e327884890270c3c1ba881285570c0c1558d3aa8c319845eb545f90222d1aa2ec7a70f52004a93bc12d07cd0e3e1c7927715b9301e10d8c06a38f14848e34cab8c6632aaa2dc31111e529461ab835514a2006411654598c5a289aa29c439271d47ae0cb91eaa8a3166459f544f8b322cf2a25c599159150ce59d859f169150be78e87d2a85b35ac8eb8932a8472bbc5aa8b1916562b5c5af8e3904bd50865978b0915be2c6c563825f1661390674d8e40a83b022404387b8a82f3efc9208d1f249d504658e843d1615) (ReplayFast.packedGroup 6 0x12141a0947916323b0c4dd8873130200c42ca8f8d11f627f453d8a3f1e0e50ec5889203161244ac5548049017e464c5d884f302de257c78e9368a40724c42cf8a030c6e40ac499877d062a1cec28e8e2c9d130a5c36f8c37194e2c541be87fd136a271c11883230d6e00ac58587130fda2c5c30b934a890b0a5c61b8b13194e2c541be86df0ffa26cc5cf8af10646328c5e18209216205fc4dd898110e626d447d8973046228fc3808b0d223a19ec8d48c191b060cac01882410ada12144b74c379d1230dc5874e89852e37ae37b8b12986f3e3461b87ef0fda0a5c36f8ca7162a1adc0158b0b0b32480c58c8e8916261c3c2ca8ac31bd62c242f18aa9225650fc6028af119461944a328a22a407329c58a90ef27bd30de6538b15162e2c4c42d8855160e2c647f18c372247212c822c8490ca6382261bc79d260926f6416948e852f43fc8918b0f21de2c646538b1513fa29ec51f8f8d052e0d043538c37160e3a242a19045161a19ec3708a35136a26cc4b989c718362e7c53486330ba6175427080d31b064ecc6268209041a328c18d87ef162e26f4791895d1f564e8435050459632329c7448b07068227f453d87f10fda2b6c58b904500be4f8a61bcb13052e1a9c8918b0f21de2c6490187ed162e329c58a87f10682328c42a8c37138e51c45fd89b3183651cca1f9482a8e718cc32686511b5e257c4688b10a8e3329c58a88550dca2c4c5618595060a1f5c3a287751ab606cc3098f62986f1a9c7c690ef1632329c58a89b5186e1ff42f184370dca2aa45898ac3243b06d46295203994e2c549018b170bc62c4c5548595180a2ee44158eeca40743bc14b9203194e205c3f95203a2462c3c6538b15161a1b8433d84830d4e2c6419187ef162e2c4c5fd8595136a26ec4b989c712ba260490e87450f9a1f5c3be8305240548766538b1510aa1b845fb8d5b1b820a7c310921c852f329c58a829706be521ca41429795e20a5c8958aa9194e521458a512b8726164214bd123161e43bc58c8ca7162a3a2458982970ffa1b9456185e3155236861cb8590852f16548918b0f21de2c646538e89160e3e344da89b3138e306c89586330c8a19446d792971926210441e82d116163c742239471161a271c7c68ca7162a27f453d8a3f1b421fbc58b9095137a0a5a6d0cda10f9951c63f887ed15b62c5c983c4011f9d44ae6538b151ce6520a353cca7162a0db43538b06a2472c4c87f84f7197608aa7e5c4f722451a9e1a08ca7162a0d9c1b986a715b602c455446958d2a3f2a87fcb091bd7329ca3f4ccd8b2a0f6c98f8ccc9b3308846cc839121d9329e5898b818fd2525ca398deb0dea4c1c554947122562c3458387e721fe2c5c5c08ca721f22b0a983cdeb28ee4c1c8928b08a8ef37aca398b070fd62b6c06187e721fe2c5c37a8b81225628c2a39cdeb0dea20041d68aa9224a177c58454358c662e52a03c441033e124a9a1c19501f542260e581f497031fac6f58b810dea2c4a5c0c6131bd62e0458381e71bca51cc5894b819bd61f9c58b8617161640845848f8d17020d04983502189ee36fa5c0c617161604e458c902109062b6c6f589fd14f628fc578854319460d8432e8d211fde07fc0e98aa90daa1df441f902315860ebc5c04dc5a3de3712822cb1915e227f453d8a3f160e150c32e4deb8fd237ac57893431632422458390210fd64112844c39528694116a038aa91bd62bc49a193b1223a2c4c56d8b0706ee1f9ca3b8b172112320c9f04deba80e2aa400693431632389c5878b0b0b322c3433d83410fd62b6c65188e711f24bec822911d1bca4f646f55407801a4d0c58c8b0b0b322c34a03949528f5525e3f58adaa92b2c1c587867b13fa29ec51f87e7162e1fac71a8adaa8f751ec578839b290f1644578547ba6862c64587800d280e2c1c5858599161a19ec58489fd14f628fc3f381bf260e38d458b5343801a2c2c2cc8b0f161a19ec3f381bf1f3643fc30b9343155243bc5849307061e2c4c47891290e1644ac4e58d3d160d4d0e2ef90ef16113e067c08b968fb707643ed8f70a5771f9c58a92bb24324f7a95dd2bb28f64ebc4268477031630cc58952bba5762c4a968c1b5072612c295dc7e7290e2c52944c70f1ae53e3687f8f8d23af4d0c8eb50ff962e1d8c09c8a409f1b43fc7c692bb16313e3671387e7162a43fc58390210bba2c243228f8ca1ff4b4487f8b191c4e18949448833144e10942998a55273a257a87fc7151fc643fa968c75b16254aee589907ba82e1e443ad8bbd259e502423b4f8d8906389c41a92bb25a2189483d87f5101e1f742f185dd15522c245ca8e631f1a2c3c0158af10a861fb49af84df1586011c28d85951625524e110835ca92315bc162888c99c3432c739821d19c1523e18285950e1e2f143eb875b0ed21dc45d28ba7291b2a5c0d98583291734ec25782e50025522632880ed18c1521ea428aa90bba50fc3278b08a90b03fca41c5e31551520684a920511022e6c801883ea33f26ec4c089b511f625cc372823115b627f453d8a3f161a447433d8207120a1a845c685490a8249a426880c5233d51fe2ee8b14a8fb1e2ca3e4bb192ba18ac5d84d8f888e363aa3ec445107d51e6a3c8af0a8f72c4ca3ccd1f275e213442484750f3a257aa3bcaf10fce2c5c30b8b0b001a251c30986f528e651d61cd8800a8e7)) (q (ReplayFast.packedGroup 6 0x21c451a86df14c21d1465985631c1a1b6e2ca84f7172a194498f86db0025521675f8e07210a2fbc3be8a611d823832a39c65122153afe75f94731c191f0e0d687c30b264d3aa36cebf14c21d149e9c5950f99484632a92109bc7116c6f14ebf8dee2982260c04b0c3a31140a485fb0bf213042b487190a4e295c75f53a196221d1c58653138ea21d345a64f958c9a19440094d259a4a51b407a8f94a30b1be411086d6a0a703dc61e4f958dae08a49894e0794c2381c261c7990985381ea428a611c0e13c47ca91951d9a01227cac81717e2521c706c5dd27b9381e70694851c0e01248c5948727ba205ca4a919514c1381e53086f71a46381c82980cb071a0d5c9a28f94a0a7381ca4393dd102e414c1ab839b2741414e98290529f2b4c7c63686d69c1b381c53086f70e8a3e542ca8e0d071a0e4c829835d0da21f32829c81714c23b345f88595290a1bdc3a2918508d6414a8c2d31f230a004a829d1d7086e4b0c42d933f0802205c65893eb0356066423a86711b6e184c9f08c45215227143738911169a2c3438d8f009c1b205c5308ecd17e21654703948519624fac37b874506ae0d6498286d1044e31b49e98e0d0fa2323c0d5846b1b6e4a3c17486710232184c065905327b21b9c6224f95a90a01248c58a610e8a205c2ca8f95291e2fc466280131f3e063493184de9f2b2984a4280492316521c9ee88171f2a52562f08bf0a91f521c2f093dc9f2b1654a474e07a90e4f7440b948514c21bdc3a28e0709ea13c47ca918b009217845f88cc50b2a4e94a47d3391f3d3e56075822501cd381ea428e0701d6012453086f71f29381e530931f1c0d521e53094718dee13dc6918c0b01ee51c2a42d485246e4f72a42ca61102e1d14a42839917e20e5c2f0918aa90b08848d386f71b3630fc0ca8013263e0b5ca008fbd0a161f42a27c7cf1bde1ee2771cb4b0e8e2d5a402ca61100a1bd4a3b4805969a201453088171ad60e9c8c5800d2016513c30b87eb267e030c771899d11ce252c2dd84cf1b4a16540248f9e9dc73d0c5304a718dbe3b8c8dc43a78fea298453890f9074d51fe71a947b8fd64cfaa3cc4012361480e8948a6094e30e6c90143a7a7d6205c6588bf116962d345308e1914e208241d683a7267e2674a3c8db70272513c2bc8437248151e658f88171c322a2c5068a4f210a1972a1cc7190bed480e7658a6094e3205c5f8800d289e2d2c6b593eb19622d3470c8209240636dc3f58801133a1b7c7dd857912fa10dc5389438a407205c5f88a6122524fac40b8e1917e200348058617151628345278b1f102646c2817d31f205e480aa3bd47303ce462c2ef93dca8e713dca39521188ce4842a39c74514c24da42e95471a63e51b407a53698c9a1944901d31f00260bf43e744cd863213323ffc5d70ba603b43ff519f9f8a004a659ccb3169a1d4ca0a4cb38e9e1d1ca064cb1a6d232c49f58cb317e20dc470c919f240647a465893dd19664e82a32c7470ea62a4c5d88b56a7bb2ccc3a38b2e996732cc9b4ccb12406467c96493eb26d24cfa658d19f24064b2456a8cb115da4da61be912917e132c656a8cb11c320dc487ac7eb17e132c6964835f2406467c658941f01d643d49a5c1b524bd4c1622f8461002532c69829203233e32cc5f89055269647a4964936919614d2e90180ef27b932c659c92c90b1636dc1af8cb317e22d943a28e2d0f9a2d74015900b0c6e32c49a553dd967232cc9d0c5dd17e14da62c1943ea6971fe494a5305a5920d7c901919f0e8a118c6c08355260a1e744255305a1ce43d442793fd0cd650a28cfd30515aa467c5945305a7d64c1458f838306ea46c2982d3eb0e8e2c8c8cfc38306ea467a901d3052316480c9f5533fa7ba2b8a982cad51576480e1bd8387233f06fc5f8518b956a1d1c558511d884212b425581b321db0c0c0344eb5a75e213a744c64d231538b637b902e9bd737ac0c780189bd74edc0c78140986f06b499f499fa2e250a49d7495f860245ba4a2cc930f12267a379d0ed06a91b16379802a8d4f0d9c1879000890b1e4442588490e7615ec704440d8f1e3dd44ca8eb4852f110c8e84031852e00c46f58b0e806330dc14b86df194e2c5401887fd06be1a9c2ee85e31612521c5544031986e329c14b86b700562c2c7c686df162a27f453d8a3f136a26ec4d9803112e6271c4c08c1b15b61fc43f78b0d162e19ec30b8fcf19ee20841518b13081a2bc4a3c8b19090a2c1c2ee8b090bc647a455444859d86271c5cd9095108218f45d8440d986e329c14b86b700562c2c4da8f8d00622b6c3f78b170fe22c344e3861710422c4c3878ac31abe2c443a286df0cf616644dd898112622c54353820900ba360c3be84e10e7614742fb86330ba643fa018c29700622b0c3878b1280630c8c65382970d6e00ac5858c370dbe2c541be87fd1366306c24283411f1a3a24380947916323b0c018919f017f18f4223884080630a5c36f8c37194e2c541be87fd136a25cc7448701161a241433d83230462447435085490d6e00ac58589b3183612141a0947916323b0c4dd8873130200c47c6893111f627f453d8a3f160e02fc20687e306260c5426888670d8a251431e8daf1082149c71640bf994e2c5414b86df186e0df43fe89b512e63a243808b0d0cf60c8c118911d0d42133c48287450d6e00ac58589b31836) (ReplayFast.packedGroup 6 0x267623690cd202e212c62b839b0caa4ebc32982df185d14265a7899d0db6501c3ce8508933b2d3c3f38b530fd604e459e8e1921de36dc91d8b2f0c2e177c55890f9133a1bd46248c8f184926765658efd194e1f9c5a992f115c62c7c57c8361133a28345278a8b02722cf45a589b114c235ac65581c89c3351a440a91191f1936de09c8b3d0b3e43bc5974cc386ca419265bc3eb177d30bea20919c9527453475a4a618412514a36dcd75281513068e7940a84b7491c12d93ae874f3d94697415189824b0c40b8cc31b6e1b6c0a88bf1185e462c1d387471526295c6b58cb7001a402c2cc947f102e05445f88c2f2316298438594751c31330e40b815117e230bc8c586db074e2984385946909824b0c6b58139201643e440081bf0b324fac1cd840120b63862617c817185e36dc2ef90ef27b930be40b8c2f1c321304961885702a22fc4a3486db1ad6177c9ee93e3037d30be41a8a61102e05445f8870b0db61d142ca8cc510021f348ee87b90b0246524f1d0f30f71125672590fa82a3205c0a88db714c217749ee864f2432518424a80128ad30ba43e9449594c216542f186770356462a0a8c4c12586216c3fa85690db635ac5308817100641b44da89bb1366271c4c08c1b02a21b7c015870f128a402c9f580bf13c630ba0a8ca610b2a41b44df88771366306c4dd8981136a200c26092c310b615a436d8d6b0e8a205c66193eb196246e40a88945185e111c80c8bef09261df481841518db6330c8dc8817196229842ca906d137e21dc4dd8981136a271c40184c12586216c2b48d6b0e8a101441286130c3a0544805849505d21f443be8d450d8618cc270860925061442836c4c12586216c36d8a61102e41b43878cc2a0db32c486c4cc394c216542f1918b008e1d1436d87f5106a41b20f4c4ef09e6011c074811b023a032c0d581e919862f7a10cc047043216546da851b098e032c073811aa0db1f343eb8519283a160416c8bdea04745fc00942cf8d8e0b3c3614ee3888e50c275fd06d10492e06a309280903301942c9855b1ef5130640b84c117e21fac40b84c117e21b6c006900b0b32185ca3488191ad6298499f8ebf1b6e3b8c5c08d2f06223e9a771cd75275e3eba75fc835102e13045f88a611dc6369475f4ee3902e13049018bf09d7f205c2608bf10db629843a280490e161654662912f0f9a38843dc4e0d860a29c2260c4c1204532ce3a78daf20663dbc68e4c2f8db635ac2b48f0f196e4c4c659946524ce2d32538c59522dd15a636d8ee2898306d453086db0e8a3afc26086df237229c462990570aee0b9442387b889833afc31981b514c220643a288171c1a517c8058595133e36dc26089c513663f3c5fd83e906be30bc65844c18b32185c40c931314c2205c60d8919107a21041688f530bee1df40bd8569178a32cc65884c09c1b19147064ebfa87e298240cc81710322fc442a8db714c23afc17e93af287e408e2f1918a9d7f205c40c8bf110aa36dc530874510a23afc9d78013035a19dc2ca8a609d7f1654a1448518b1a2142703c5c50d8d223e371830f03be0cac47f88f913022e7c02e8837178520665309129231651ec36d8817001a402c2cc881d103235ac53088051e863862402c30f189e431236dca61102e1b6c5f886f528da1e5c6db880510ae51dc9614805902e298436d8bf10dea223c961880503ce462a402c8171c0e386436d8bf1111e4b0c3f5933f061e42144ec88fd1d7e00fc65893eb100a077c03d488fa10a205c36d8bf11d7e00fc9f58a6128da1e5c6db8e071c32223c811933ea10b3afc40b8e071c322984a3687971b6e1df436d8bf1173202bc6534ebf902e381c70c8a6128da1e5c6db931f02de1df436d8bf128d24c4c8058ebf25861fac99f9085231643d44e589d9107a20fc31d844f143e32ca87ac8fd129e205c36d8bf10fd64cfc7038e1906ca0c3c40280c30c2e166403d869b8d3616ea842c8170db62fc453086f520163afc0f392c29d7f205c7038e1914c251b43cb8db70efa1b6c5f89469088620fc4eb89c7111e4c1c99f488f902e43d436dc8171c0e38645308ebf25861b6c6db8797280e4e8421c8ebf2586298440b86db1b6e1e5ca0393a11c0e386418b885b06da4214496887910e228d436f888ea10b1d1453092c3102e04e4a2f900b210a501c9d0885b06da32dc989823520ea2ebc45f91730dbe1ff44da89b3138e2e7c6bf881f1a36124406981b901b630c49ee54079aea4dee9d78848a2e729843a287cf0f9a0ba42c68e1f26f64e82842c85b06da3c8c202861d146a209436f89d10f9e21dc8b946db9d7e4b0c42d88171c0e38641b68a610e8a200c84294071e4628d436f86db1c1924be202885b17de42a44ee8151125d501e75f8e07210a4b0c42d88171c3229843a2948513b227744388877146a1b7ca0394870bc24f7436dce890db5521e03a8a610b2a32dc75f92c310b6205c7038e1906da08d49899075175e22fc3a2918b0346124c91782e905d64cfc3e893eb074636d436890e8a80f2984a43816f263e32dc75f92c310b6381c84288171c320db4a4289dd10ee08d49899075175e22fc44088cb13b221c451a86df10f21adc3a285950fa20ba4a0384931c3e123c0dc817327420fa4847831903fe084c8d3823100260bdc5ed54879d7e4b0c42d8e07102e3864a42931313b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cea383c13900561c1c08846c58bc62af213ec13916da04e413e87f115dd09f613e927f06061db476e427d82722c1440b89d316be1b143098b2b080200345b892570bc62af493f876d1912074c35a85dd167619142e98c69098e07bc076827d21e24a8c0098a91188a3d143728ad699131db418781391e66322458c928f1b52409c51581310bba004c7f292ab1675274e09c87e916e2342c49347078e0e00aa362c1390fe22bbc7db835f0fd22dc436293a925fe0dfc55e8d811fbe274c182927f1b62415c6f790e69fbf04e493f876d16d93ede0888ad706fa2dc27d6c6ed00553ac637c802a9c9313a42b2856b0bed1a063408dfb863a239a6fcc0ef06ba08a482980129a7b307c9eb835699671d346594ccd840e1e2c222906899071d448228cf6985f45ec057876294f329e49564b9d995a45e24dbc6170c6e2eca080c34f020216ea4d8c617168120662c784dd0a351f164db8d7a8763077c1ba84011a7a3e0464489cb0ea60c5418988fd1f5a3f7a1d0cdb70e790e6e16a84a883fb1d144134185835a4d3a088ce4903fa2d7c08883a103ce25ac0c28aee83fb2db40fdc6fb021e165489487e903f2012466684f10a36337c8644185957a01245828ad716da46543f484e10f8a2d52088c1fd0222163c08781c90fd61f9c0fd839b1f964c8c0578b6d030a1f9c97281bf16d62c945a18b350802185c31b8506830b1df40c290ad0da50e6e3f392e5037e1fa40068ab7164a2dac2008ad1169e2d0c0ef8fcf19062de20fec10f002a07f2156c3df206e064417086d483fb1d1408885890b1e20041af810f03921fac3f387e9037e0ec4972877b055a0ae40fe800d156e45ec0618259194e4c741888dfa84b30f7c2358469002507f63f387eb0222162408781c926460f7c2358b9c8223044412c855f03f90966400867904b2146c2ae8112822304440fec113009207ee08780148227146c28c84c721e9044608781110a360054024411180ca200408781c909ba156c2a792630cde3dec08981ab0c66388493e839b0a32004c27087e7037e4e749728d6525922dac5b68111191e0efc7588c2f288504468888b4e821f1c2c2ca8111021e019c2ae93f4821f044440c870b100216540878f630cde044c0d581b11c42465400984c7198a1dd426f410f82221c2c4008819073649f42ca87e703921fa466f8fb7098e00348ca917b1ada043c08985d70cee26c40458d13242d044640c870b100216543f391271f3e044c33c86770afe1fa487d811107b6485c009878f0c9618c40318fa127e904463858595100220647cf81130cf243ec3f491270cee15fc0878111073649f43f381c9001a45ec6fc8d6d0c62018c0b093f503fa3e844d884ef0ca202dc009908b27fe07ec9d549b18c660cf4332808718ee485ca11877d136143ee033855f27e926c62a189b1220920662ca870b0092465428d84c7103243d63f484dea1e7427c90650cd819602da850c57f0dad4216425912d109141b60c281c916d9061695686a50bbe449459a40d981b20612822cb8b1ab532f60778e651fee0a1c3558cbd243e15ec3a14f7d87ee43127b2c78f0e793d6e34687f51c2a1b8408a8b5e97972f2c429860d0c1e15ec0094bcb82762f2a7a2c08b042e4ba270cc4071e8a3df2675c6ff19d5197e2318393036a4b4425682b123d90bae1ba82eb088a1e1c32f4865817e223480188649b8b205c0e492e48c6b18d431c88909b6f0efc7d487d09a1713dc5ca86f12241302e60584f71e261bc407685d30b0648b2671c68d236126760df915515d5211e9d792608f5b330467047a98c3a22120e4c7e9039114263f28c271e6107260e48509275e1ea43d68d6b28d20b7c3cf88470c6643bc09c88350fce06fc7cd8eb3259230bc67189cb138a23c448c8311061e329c4ce83e715ee048430b8f5299c74e444134c2f87d20fdc1ef8ca68a1307242848de502721f9c4268fe319c60b9400985891a2619bc8b881b3009218c42ad85128a13072442682e50a1211c400985890f3a30ba284c1c9109a0b946db8dc50f2e1eac37d80131002062c1af86730c261f9c96481bf194e1fac7ad93d928d20c4441a90ef1d66142441389cb11fa23c46858a0b0cfa37f45674dc59b6e51a40df8ca7062220d48778eb30fd6072442682e51f3635ac0a893d911ce271441386130ce619bc0c585890b2a42826dbc1bf106a43bc75987eb0392142409c8dc521ba1e447cd8a4127b22d6433d8db70bbe4ab2685c311106a43bc759850911fa23c419680c3262130be00a81b68e230b949b041c98fd6347c6538509027220d46178d0b19861f9c0df90ef1f36212c4248eb307ee290421b8633275e1194388867b14a628445478b3f24de2cc40e492a91bfa26c2388c4650272290465383f7106a3acc47888e712c2272c47c87112492185c2fb88270a3a1d1499581508e230fdc388925525e64ab26dbcaf5284220146fe8aac9a17347c6858ca29a3f212c424846f275d342e4ce924d194d330e4248d0b275d30be42588490df644b2284cc2f0a1221349d78925169d32ae0d68012985f142409c8b3d1c321fac571843708ba1194231846719464ebc57c8013243630bc68985810f5636dc0da85d31ad62ac46618b2e985f4114284c509185e11cc9d788490a1230bc239847500261e745a74c2f8a1221349d78d1f169d) (q (ReplayFast.packedGroup 6 0x28045218b1d12662a0433f8b230e7a09ac6478e3d0795323e18888091226271c0d390c30bd62a0449993af191e212a33fc8090d161d3c33f4c8f8e8a10dc78092cf0e3e2c8a540c7910f2e2c8c7dd8b208bd7271c40483f7034e2094309813912260c442f58b1d0b3e17b458d83cd0c9e30c421b8eef0ce64b5c2c681891c8917ae4e3880907ee069c4128139019e23ec188932106f2384a0d3c139019e271c40483f715021d144138613034e17ac718859f191e36c47384c8fa8c61ef47774c739b8a297a2f5c5eb124a4eba505c4ab24da443a2f5c9c707ee20245408745104e184c424846599ae1e746559048834f20241888a810bd624cc42d83bd019e271c1fb8745104e069c232912314152ff633d8b2e94172c84341867b17fa1d6458f4465950217ac42d88fb1416194c9d78c491f8a323c23286ed158a143c58f4a0b877a0c4454089c707ee20243a28827034e21222f5c3bd0622033c4e383f710121d1441381a70272518c2f59409141517ae5ad85eb16c624cc3ac867b16a1282e505865318e5282e06780131f8a2b4c8428835019e23ec3768b5114163d34958925c834f184c09c87910f2e1e743cf87bd275e004c33a81a70eea50b2540c139019e0c445408cc30f2e39e42f5879d18621c4462b4e7999861e743cf80130f2e2a0409c80cf0622216c73c871108ce2c847dd8c311ce139e6661879f281539c6718859f163517ae2f58b44971f297c50e8b8e9c632d1442d8b1c9b8b216c5214db190b62cda661ca81019e202418883bd28c6330c89181391b8a216c58e8b1b0b3e3eec4998b210cfa31246d88b1e9b8b04e45a28b370b3e3eec4998b5b0cfa31245a88db1909248ec0cc8c6d230d2a0606783f7062226c45fe87911012244c39e826b15020f2a5fecb6310b62c8a4d8c139019e121448988fb138e20241fb8311077a26c43fc8b6302a22d0452b8a15169a36c4287882717fa2b3c30d861d03c222144c2942d0df248448174db196c636c41bf81b5156936c61918b6306fa0d9c1bf878d15fa2ad42318c5293631a3409c80cf090a24c447d89c710120fdc3fc93bf13622d8c5a08a1515fa209c1b385991d2e43145fe8ab5054206d46ec85450bee18cc6194d41819e287452f848512263c0464d826f02463cb22f5cb370bd62d6a33fc9131ce21c7c33f49858bda169c0de91d28cff391c1e845eb8b3e3eea2d8c2a1242a17aa067c0cf07af0724088c11116da1c344c243ad87ae323a067c0cf0b62003447d83f706220eb440086f50dfa4ab47988ad0875b0fdc188835f07560eb41968e3101863b12067c5b1001a350447d83f706223b1c59286f510020d7c1968a0b01862b140678aaa8b6335044e3880907ee205c2d8928b26ae2c744138d2f1b8a3b246a08a0114860fd22d8c5b111f60fdc7fe867f06be0eac71887e91b6138c61fb8311065a282c73c467f8b6238c41fb87e91b623b944e3880907ee166450c8a5b0c2e19fa6d8cdb1169d38c647d8ecf1c62079a767c3f706222abc7be8f3115ee251c56445b18b6235047958ec987ee1fa458f8db191f636c47a18af89b6343148948ab08b63271c40483f7102e16c45088a53167e49bca28867f904e0fd63a387510ea6121448988fb10120fdc18882551ee219fc3498e4704ea0fd48b645b19a8220241fb83110cf624cc9458599168616c46d2944a8b6323ec4b981df0dc616c41984d419226271c42b8be3087a1d14780826b1a8236c43468151090623ec4e383f706223d7c7e78ec91eca0032764c8fb138e0fdc40b924921f24e2a6d8c9c71f8e244c21e8c9b02962f8c2a5831110ae3c2c24288fb1b62303444489970eaa1c543f481509b63350424188fb07ee0c446d890f91d9d36c61ba8ec89a830c4447d83f71ebe4ab2685c1c9153d1fe67f18f1d21fa4dea242c9c710120fdc1888d0b104e34bc3a28d411532215467a8a9f21be29fc54a859912661fe42428a8b0e022a523fcc8fb0ff232e2242c06f00da01ac027804b009a3f8c8178e75090a269ca0a4d419b622a1c2cc880900de01b4035804f009601341888d411cea24cc33d8f3a9a83271c68581c9153e2a547e38a7f11f60fdc18886f503ce29ac7988d409b63271c68588fb0bce003486f8fc714fe2a546d886f50186079c5354d0b91f6185c5438d0b153200346d880c314d63b9c79dc7e915153b9e47d80cf14de282c4f2836314fe29dc37d896a9b630034037806d00d6013c025804d07ee0c4419683311b6229ac3f4940d03be033c5374db1801a0dec6a0cf7d14de251c53b4d0b8c2e2a1c47d83f70622178c5358d0b0b2e16bc541832d1cc60d9c53b4d0b9a160c441fb86170bc629ac54388fb1a8202f4196836714ee398c4cd4d4190120c4449989c721be2154861806d00d6012c4898d41116623840958ee723a535064048311126629bc51489e7009a23ec1fb88c70bd6358c67f836714fe29dc6d888670d0e3dc46a04db18cfe1a146a0ca8b02662a3a2f5c6930bd5342e4e3861721be215486187f500da01ac025891311f620241fb831106fa025c1968f01193602f42d7812b126622d44718ee6991318746224c6985fa06d44d284b11ff2488a548c06700c618c24e9c33f0fe207da3b6cd41104109f63f4827c86870e5c825427d84fa04e45b8834326191c1e1f88c4484fb04e44e9870704fa) (ReplayFast.packedGroup 6 0x1c040fe8f6318d24e8a275c0cf07ea02645b481df16a21c041fb8809138e00ac067809916d20c8c1de81b5102e07f47b1930525a212b41818eda86530fd401389c7218620241fb88250a960a8424288810622378204cc02b0906244c47d89c710120fdc188832310aa209404c83290296372c22583cd0f1a10dc18292d1150105ee1fa89c721860a8440483f7104a152c24280271112239444288c710d622d4489831103ca344413a80ad025601d40bd8c0c86530fd401389c710aa430c40483f7104a152c150848510d622d444080990056244c1888323036a112c2d8850112661e3462984371e02326c0de80ad0bda04ac0388e7c8133271c42a90c310120fdc412854b00560fd4013848511f60c441918a5b09d607845a18a1f0a0216c4194893325f2398c95a402b819e00ac9a48b688057033c2d78ab90132033c2d78ab90056205c19183bd15a620e458083650f5120e61c88e3c8f5316bc0678ab911f60fdc1888cf28b4b009c43588850b6222d443389330b4a04aa2d7c02b11f6271c40483f7102e0ef442a8825089616bc358cdcb0a0116be191835f273638f43c6450190120c4424283f5004e271c1fb88252186152c2d8893311f6384a225c3f5138e215486182a110120fdc412854b004e121447d83110a1e0df41968dcb1bb216bc66141e187ea271c86182a110120fdc412854b004e121428087a8813323ec965402b87ea033c4e3880907ee158c04c86b10056209c0f08b4505533eb47588a2d16a107860678a5f07ea009c242891310120fdc188861d0c3607841e691d3052639320f0c61b0c3a033c52f83f5090a202418885ed024e0aa456987030df22d445ad81e110bd0aa652f802703be3b7c5a886ed1cde2d6a015c58d01321ac464780cf1572297c2b1808911f60fdc188881b00562d14154812314161d445a887031e622b4a154c3f5004e1214498891310120fdc18883cd23a620e4226844b037a0aa42fc4a0b87ea0a843a280cf14be009c2428a0a991f033c52f856301120fd40138485138e20241fb90c3104a1d142a582a100562d1430e8a0b9c9a35045b18dd91e3a077c3e9830515a51ac606789c710aa430c01589c710aa0fdc40b85e3271500ae3a28fad005637b40a840998b1a271c40483f70132215486188250e8a184c3e684ed8b0619ba04cc58d07ea074c06788fb138e20241fb881706220c8c1de8ab901863cc47be832d15a62c041af830504c21f5c11087451416209c1a99321197e02621fac1c1019e23ec40483f70622358c19880b909da323c6e28d7907ea0704067831110120fdc47d8d63066202e42768c8f1b8a495c1af81b50d622b4c08c83631602497c07580130e0220244e381fd8b1a50fc60285830c2607f43e646b18382033c6479257036a0fd418883f711f6358c19880b909da0d7c182870318a63914738801318da0b9413086b10f9d2a4e012861f0b5e2a4c4424e71836a39c46294e318f1e479a1fac1c1019e0c4440483f711f6358c19880b909da323c6e2925706be0ef41fa8b0106c60d945698ab9060a06d4258933b1c6239c60ca91f09c632ae40da8305096231b48748ab887eb0c4440480cf03820fdc47d8d63066202e42768c8f1b8a2d445b88a5f24ae00941af89c712e638c4569837b157206d47b5925f023203ac009858d1ce2301436f861320de209c5b187451e3a3b8493f83f49ce3033c0e088fb06220fdc19880b9191e495c4048d6309da37145a88e3115a60dec55c8f6b16e2297c012835f138e16347228303180a184c93f882707eb2d1419e83f49c8b06d46d889a49c630704067831110120fdc47d8d63066202e42768c8f1b8a38c46bc4e3d860a4c145058e0c9c63033c0e08c8f24ae13b418283f711f6358c1af8e19936206d44d293050e1e36c26e2d25706be0c8c1be837f10aa1e3497f8abd060a3dac4d881b5134a4c146d88eb10e061be4a198b551c5e2d7a6d8c58d1bde1f546f88ff9209135e60618ab89987271c86180cf122620241888933012e1c7c7804c8f91f60c441fb8331138e20242da882495030c8c1be878d06ce2bcc90e939a93630c1496849859e3a1cf2276c3f711f6358c0678b6906fe2adc67f8b2506220cc40e08817077a0c8c95e80b906be13b2280c9c710120fdc412861d2186152c2428913062226144d841c1819e271c1fb8817027207042809347150130367348f0095033f3c5a149b18b6224ca4ccd0fd133117ae3278fb31ef114062f585011333448c7f187a7002514060e0850116c117ae0e0850121fa2d82280c3f7138e20242808827038204e49c8450183820fdc50c8a5b02722d0c188848510121d3433f8d78838304e424288fb138e20241fb8311034e430c41287450a9607044d887150e9e05442f58a81181a0cb46e58e0500ae26642808c8f1f9e292a647c809062216bc05e8a939e7224ca280c74f0a9620242d7850095030c8c1af837d0f1a0c1438188510f9e1e7c0098467207117ae4e381a710120fdc4128139019e4c820e0c9c7034e20241fb88250272033c9908a810bd6271c40483f7034e2094861854b090a244c47d831106f233fc4998c0d065a372c70c8cb9038222146ec87151f761a2438f815107960f4421b84390142219c5298a3b0f2e1bb45494a818bd6271c40483f7034e2094861854b0e8a04e424289130622))) (q (q (ReplayFast.packedGroup 6 0x1ac036804d00de012c02781c11cea143c54c86e50462023c3f794170fda29cc53b8e29281a026c104830f03be23541a2891a834f2a5454f850f153216e442d8a7f0d2629ac2878a990d6229cc1be85b910b629fc54a8a9f00d601b4026806f0096013c0e08e750dca28a44f3867f072629dc104830f0b4a235446981a712f62e7c53d90b10692117422a8c5712422a0c7d18e068d63143c54c85b910b629fc54a8a9f0d2629ac1cf867e8d272a642f08a830b2a30c432790f11806335c0c48bde8cff143c54c8a9f152a16e442d8a7f0c3706d49fe93af287d16e62878a99152a2a7c035806d009a01bc025804f038239d437285b90ffa0d7c1b88383070e29dc53f8a6b19a64d2c9d745b9953e143c54c85b914e6186c1b88383070e29dc53f8a6b186a03bc4cd461b8b7229cc4df8877137621cc54f806b00da0134037804b009e070473a850f15321b94049808f012209140ff820914ee434c53f936309260fa41f8843714f60d541ae8c79071a315c82545b9937e21dc4dd8873152a2a7c035806d009a01bc025804f038239d42878a990dca024c047837d037a16941228a7b14ee07fc236835d0b5e29fc8f58fae8a1f13ac2878a948b6329fc2d7c40126c5143e035806d009a01bc025804f038239d4118850f14fe1fa40df87eb281a077c371912914d60dec04d88d511f63b2c97d839514ed1696035806d009a01bc025804f038239d4049808f06c6477a287c1bf089601ac036804d00de012c02781c11cea08c4191837508024d8c49688d70fd25034371809a8a032ea40fa44e9a9120ca698f8f12838313a454c81c1065113ae3f38a9c89d308c40fd8a94890b1e5c842444b90ae342a1a9c85b06a50fd62ee91e915050d4e3f78a9c865317747e58a8284a7094c3fe42a99b0e37aa149c43710962a7a13ac37d10aa327a129cc131d5907f63f78a7283c31e3c3ad873d0e761f3c3e6899505a615c42a683070026289c034883302c22f1c20641d58126024421c848c83831bdc54a41bd80060df47a4414b82962db20bdcf3f040631fc2b684e882eb06b4336942e82ab0e7c4d2414b82222dc409885b8815b3d6c5b640998132187430d88888133209441084050ea22222001c8fb038200ac04c8fb71d2e02b447d83f7062207040158099019e2dc456b850f07ea07547418b6d14ce009c2428931138e2024001814b110a169c49991f90cfe37620a5c5e70646186c4138545148a4d742fb8633287d000e05688fb07ee0c440e0802b0132033c5b88ad70a1e2d541918b6d138e20245a48fad0006052c30f882682971d345b388d1204e004c325943f26b9000e0e0802b11f6033c5b8809915ae0fdc1888fb7065a0fd47418a67090a271c404814b104e009c44489971102075473e80bd1266000c76f414b87ea009c47d81c1019e00ac5b8809915ae3a0c242886b116a222447288810a1e2d545b68b491f5a02b41fb83111f6e0cb40ea8a671226202473e80bd12663b7c549868516ce09d45af8761025605bc81740ad819e07040158b71013223ec1fb83111f6e0cb41fa8ad703aa3a0c2878a67004e12144e3880924ae2cac86188250a9605546ec83290d122f5204cc1c1019e00ac5b8832304620264056925727521402056c1c100562db418280cf16e20c8c056835f06fe4bfc70c8abc815b0c440e083f500562db447d83f7065a074c182870f21d6030c55e4099838200ac5b680cf122623ec40483f70622026492b8305015a0cb46818147157a05d41e640ad838200ac5b680cf0132495c1828b7112260c8c1af837f25fe2af44d88437260a326c72281231d622d2204cc1c100562db40678b71122623ec4e3880907ee0c4419188250296372c1e6837f27524bfc21b89b1157900ae0e080cf138e20240159257013208c450f80ac813302644e3880907ee033c0e0802b24ae209447d83231c56112c35840ad938e033c0e0802b24ae430c40483f7104a152c1fa82a1004e1214489831110d616c445a8933015a113421e8a4303c205ec002920e815b271c40483f7104a0fd44898f01193606f42f6817a8133271c06781c10056495c861880907ee20942a583f50542009c24289130622297c593843d1e02326c0de814b111222044cb8de105421a4c38f875480570fd40e980cf005602645b481fd15a60c140568b510e0643aa056c913019e2da40da8ad318a610dc64d83a9060a26941fa81d3138e20241fb881706460ef434680ad04a6050c0a581230866209c5a282b917e20aa472282610f9e4c14388878f23e242dc9a840ad922610dc780826b1936033c1fa81d316d20c144048311015a049c4998b450cfa33b41548b63289a1cf41308c6d05722952129c3f51226033c5b481b515a6314c21b8f01052606f464d81c114be12144e3880907ee0c441de84eb04a605bc0cc8353149a209a1a9c7510b49094e0da8ad318a60b841d4830518da1204722835304a60472275c0cf15a60ea45b4830521d107f61fb89c71262121406783f5004e00ac04c81df03b623ec18884eb06be0cb448983931602365c0a384491e022d440da8b6914be20242ca943f0e0207f47b186330c26209c3a287d705fa0c0c009927f0ca22d1419e85f719de15146ec44eb819e0fd4015809916d2077c5a881b511f6271c40483f7062213ac5808363065a02e408c8595287e) (ReplayFast.packedGroup 6 0x7fc0e08a7703fa02442218803125a24a443c8c1b069e329406986330b86318454141d5809a013c035806d00de012c072940d02ba2a542ca809b011e29bc3708a8f0436087c36f81c10b7229fc11787cd0eb61dbc6e981d5046a42141564235809a013c035806d00de012c072940d02ba2a540478a6f0b7229fc3708a8f013607fc0e08a7703fa29ec8dd8d7b153e21e442c892d0121075604d81ff038229dc0fe83e923920752117c04d009e01ac036806f00960394a06815d152a1b84547877d0f2e1e3c54f941510b208d20aeca9502ba08bc53f885905262a7a0eaca7b0f8a0752149c08f14de01bc036806b009e012c026870f0b2a35cc9d78c2506a639d2117c08f14de234433f815d8136023c53781ff03fa0134027806b00da01bc02587fd137626040ae941505263464547821b043e2a544df8877012229fc182880b136a26cc5cf822f1836070453b82ab086e0d241a78841061e034c3198a73081e0bcc54180db02aa29aa179d2330bb50aae0478a6f152a026c0ff81fd009a013c035806d00de012c3fe89bb13020574a0a82931a322a3c37c821b043e26fc43b809114fe26d44d98b9f045e070453b82f3153a10543f78a730bba42c454180d319760f7c2ea801305560a2a179c09b011e29bc0ff81fd009a013c035806d00de012c072940d0ffa26ec4c0815d282a0a4c68c8a8f0436087c4df8877012229fc40589b513662e7c54a822f1836262c4e38d5f05e61df43cc931f107a2fb409e86330a3a17a42648a8685e70134027806b00da01bc02580e5281a34441f4808f14de1be404d821f060a12bc3ea81ad108d0a4e0fe87fd136a26cc5cf8a9502ba217c117c04d009e01ac036806f00960394a0694150cfa026c0ff81c114ee07f453d91d7062e4344499859921bd05760fe804d009e01ac036806f00960394a0687fd13662e7c04d81ff038229dc2878e7518321df40ae8a7b21a20a4c712415d8b4a29fc026804f00d601b4037804b01ca50340fe809b03fe143c73a8c190efa07041798a950ffa26cc5cf8a77011e29bc117843726a20d24633830f082629cc1f2815d235508be026804f00d601b4037804b01ca50340fe809b03fe143c73a8c190efa07046329107045d16960fe809b03fe143c0e082f30ffa26fc43b89b3173e29dc6bd93630b4a29ec1f48bac8a1f2a540fe87fd137e21dc4d98b9f013607fc0e08a770a1e29fc6bd80910ea9217e3588a9e8a1f026c0ff81c114ee07f42878a7b21a2389454f84371891143e0478a6f0df20c1499b878f0136087c515806903661f549a7884681cb039454a429b8f7a19e2072c0e510be023c53780e511a229fc42d850e81cb023c537870301360704037806d00d6013c025804d0bba2a0c2f18a6b1b6a13dc73a829b060a2f1417180e491a318a454f485f90aa143a423c58d00251d5654f86b114f51a4e42088430fba373a048c1c114ee07f404980910886124a04dca95011e29bc04d8a8f0dfe1a4c98f86d48d270134037804f00da012c035808f14de026c54786ff1eea50546648a9f0b2a1a4c3aa877d046a29fc2d881ad0f531ea4535483981a631823d4c5e10cee19445414235838229dc0fe8443046a39646a64755811e29bc04d8a8f0b2a1bfc7ba91770faa1f348fd82b315062e9c2f08a6b035619e2349c09b151e19fc54f8cc91529026e04d8a9506a719fc86f8a9f038229dc0fe808f14de01bc036806b009e012c02686b114f618a453f835310b629cc54e83eb20f60754a0a89290b3248e2314c70f0b2a35cc9d78bc51c1a0c143ce8013035a30dc7fc86748137026c14dc08f14de2a543878a7f038229dc2ca829b153a18a454f84430b4a1b847524629952a023c537870f0b2a07049208d730d6211dc9d78628853707f40478a6f0d2624b4495892910f221c44e38c1b0ffa0a6c54f8d730d624ebc53d866f0db7184c46c429b8dc22a2c0e08a7708862fbc35e8d8905351ac6a038d750f3a211a349c1c114ee07f404980910926387c21b844314f61b6c54f409b952a023c537809b0b630c142d8467f811e29bc42c885514fe2a7454a85b9937a38322d2c1c114ee07f42d245b1875243a22d2ca3518ba08d2040c08100d10d0e1aa834306b907064cd809b038229fc0fe808f14de03bc7318a8720a639cc319864f0c9a2a7c0098859101a283c21b8f4f0469143e3f68a9c87eb202c42043458e0632120fec35f011e29bc0fe8a7f070a0db41bc8a6b14ee29cc3d6899a83fb023c53781c114ee0d9c1b98a73016229aa0e0c5dd1506023c53785e314d6069e023890c811f143c54c808f070e29ac1c18a7f06e229dc1be83f514e5026e2f18a6a811f023c535850f0bc62a62047c06b00da0134037804b009e070473a8093011e143c54c86e5034e026c54e8bfb137621cc122820914ee07fc4df887710aa02440fe849314fe0e4c1a28a832196403c53981bd14f50d1628785dd153107f6035806d009a01bc025804f038239d4049808f0a1e2a6437281a701362a745fd89bb10e609141048a7703fe26fc43b8855086e266c86592430b6229ca04dc09b03f9094e37287fc8137143c54c8323034e01ac036804d00de012c02781c11cea1b9411887ed281a026c33d81df11aa094c4b988fb10b21a8453f85b70bc617741978a6b15060c3c8958a76834f069c54e8a95153e)) (q (ReplayFast.packedGroup 6 0x36f2121c39f0c8e192c0098f69046b06d42ca8c691ec5087e40190c683cf163c3118670819f033c1b881d5873e06d457f8f6301ca01ba0e0c1b51ec645c463484ad01ca4ebc99d81990cc905765488308819f02c40da815d019d05de0da839f0ce6087c602864d0b1e004c2108c1482bb02c41cf85dd158e2b44072c59522e231a47ca40cf9ec62b42038ccd7002500d6328931e806700cc0388a2e806700d452f8a5b0066294c88a918081373604039d31f23f901c601a85e314bd00e637f84f70ffd00de9df865e806b00e452381c914ce00cc52986fb006a2e7c01b85df145e1fac0f38a37148643047668a3a806b00cc52986fb0072291c01a8a4303ce177c517403580e228ec0e487e714ce298c01a88f9138a3f1c187836108023db2038c4830066294c4a3810f14b500e6019912514a500d63f58a36806700d435b8033001a292c2cc80710072293c3718a33276237f46f28da3074a1f9c0df8a3b071e4a64531830f1f2101c60ea8034806700d40ea8035006e00cc787898311b600e4527807100e628cc04d8f4b24d60dec52181e7145d01ce0388f0f1306243c01a807310021c3452d407386be0e6494c4071837e00d201cc7e9006b297c0678a47006e00e40728a6714b608d451782ad090605dc52b868303820bcc51d807114660ea418280351216260436586c70efa1b7c37090570faa371c52787690b16382488740359476033c5238037006a4a641a68a37062e057451f407180e600dc0198071006a1b94787898311b6243c122824305320bc4474891f069e0d3418b845485e70e4c2318e648383033c52381c114660dc41be8a3b217a28da0e0c0cf148e070451d8367016228da0e0c0ef0382334a156c235145e297c0728a67019e291c52182ad06da491451d42ad948608d45178a5f14b6033c52380e514ce00dc01a80390c9e49143588a3b147e10e484782f31216298c4c08352846b033c5238a5f01ca299c62b8a5f055a03945338a5b01fe033c5238437046a28ec23a84730cc6004c2c681b6846b00d452f80e514ce296c11a8037069e242c4c082ad019e291c01c864f0d6228fc1798a6306a7212483d877d14ae1a0c36542f3806a00dc1a78879125a241c4e38a4318e623641f8861320190ab60728a6714b608d40678a47055a518470442ad819e291c3588a3f02ee295c3418037006a00e496b877d0d96260c48793bf21aa28ea149c661227105de3c88176846b0dcc1c28a3b277e290a0e0cfd70cc505de8808e09109505762078faf0d5a198a072ca5b0382039451d8037006a00e42ca82350dbe1b943708a33149e0574149834f121621e44c089d918be295c3ac87ed0f9a05dc5314293886e110c90e8a4282bb28ec1b3815c846b00dc01a8235121626ec8a58a3f05260d7c1b3836d06e228dc5218a330557103c4b64293806a00dc5fd90b114c61fbc51b4235806e00cc01c88731302317c63f86c914ae293c3be87590fa61f34174870314660dc4122422f872e3302072c1c1019e291c0778cbf01ca004c0d586511866296a072c1c1019e291c7318a4b101a039411780ef197e0a4c1558eff04690aae42c8a5b14864c1417e92d085271b7c3728a5b20d628ca11ac037252a351452b877d14b607f62ca87011f2d039652781c1019e291c0fe835f1ce62e142798e6503320392117c35f019e291c0778cbf045e06ac328811d0cee142c2ec422f819e291c077801301ca4b7424d924305aa4b42072d30518da290c86580e4843f194446441fd807200dc3708c7f130226ec0e08d8317f621645318a5b148616540da839322c630120e0c5e3145d03ce50982870861033e07980cf0392299a0aec7f1146d033e0798039006e0574525859f006a18dc2e789571302033c0ea86ca819f070406785bd0d6e1df452d87e9149e1b8c519859521f2379440084950fa9075633d8efa83830574525859f006e00d401c85dd14be07042e78957130231fc77d41c18c6e0f5a0aeca3901e7177452f40e586f228da067c5dd14be026e3858a5a81270c649dc4091897224e449a84d50e8e149a047c6f707b501be2ee8af480db2c5c7e78b0a80d73e345208815168d013e143827f026e04b42988068809b021c04482590321011602283ab28dd01163f381c9128e1fac37e80451d0e4a4a022c7e7039230bc4a387eb037e1fa408886fd009a0e3c02292931eea07fc02780af26660cf40359457061e0e3c42b84012182241c4e388fb1266370465c852480d72bd42ef8aa6809f329c2a18d6f009e2ca45818abb196e2ce2027c04b019e241c868929915e627e47f78aa6808b13f427f804f128e0724022404f92ca004c37e8f75043603cc61e404d928e072487c80458fce1fac94940238096008c79e80448097012c54c84eb011e29bc0258a9900d60e94539839914ee0c3c1d78a6b06be013453f804f080216bc65a892c80d7012c54c808f14de20043868a94809b023c537804b009a2a62027c04b153213ac0258a99011e29bc2258a7f009b369454a404b809a013c035806d00de012c072940d02ba2a543708a8f0dbe026c0478a6f0b2a024453f8bc5263e1b440d68db50f5102460ea8a9d02ba2a542ca86df038229dc0fe809310b608bc0488a9f0d621f3453d8745223502460ea8a9d10b60134027806b00da01bc02580e5281a05743708a8f0136) (ReplayFast.packedGroup 6 0x2cf452f8b4714c62b245a18a73287625c44bd811114ee2cfc6aa8d1915ee07fc1ca91c294ef298c0fd4a7394c62b243f48b3d0dc629be0fd8b3e94d71f9c8bd488d963a1fa459e8a631592282457b8fe71119298e5318aaf21f22d0a531ca63037d299e8c4883e94c7282406181c91bca1f9c0888b1d168e007c9d88af694bf1fd473f4a5b8862295e467821094ab06ac8a0811694a70dbc5e14a4f91ae0d4a526c76f1065292e137826d11b5291e02b893a948b06647014a4381ea3fda51fc4691e2d28ee72e8742947310dc9944a37a3ee0f62519c1ef022d28be239924e945b05142484a2999764c7c8a68012942735445774a0fa0da2da24e9c9d30025076e0ed840713ed282e55985e1166127ce55885e1165d279e827885293a711ac37749bd96c62b9c1b38afc936346e43b643b382a22082128c119022e09441d949a196e22d5460c8b5e93370344307499782ee239a4cac74f0e9a0d4a4c1ce2915a641c4580496f893610c24b2cbfd1661219e4b089cb13b217e42fb8a5d10cd0d861b0829d10f21f124abc49506a5251e4be8981138e276c84a80bf12730f5c1a94099940a2ce400f8ade8127473425540338066024a025c04b0131248e0258b8e923f012c6ec42978066012c14b46358066012c31a491b809632ca486c0330096404a432c033009621921d8c04b00660ec246dc04b0066471a46bc04b00665242468c0331541225e019804b1245224602580331761223602580331f1d1976019804b0cb9222602580331a41204e019804b1025221e019804b29010fb602583ec910b012c0198f088043012c01980209103012c0198ede8a8300cc025854087ff012c01983fe90f700cc025887a90db012c01991d090d700cc0258faa803f00cc025801e90d3012c8ea42398066012c11c486780963652020c04b006601020a2c03300960512431c04b1c092186025927890bf00cc0258bd4908f012c0198e348f8b00cc02593668f5300cc0258f928b9b00cc2e6440b8096102a3aac03312dd1c4e0258033112d1c36019804b1735017e025805e8dfb012c0198cf08df700cc0258e46853b012c019829c8dbb00cc02590028d93012c8d7467f8066012c71d45a78066169a330c04b1f61186e0198e90805b00cc025802c8b5f00cc02589f28b4b00cc0258ed28adf012c7ce453180963dba287c0331cf9142e02580331c9913fe019804b1c6d002e019800a89d700cc43444e78066218a264c04b0066396a25cc0330096397a24dc03310cd12560198860889700cc0258b8c886300cc025889087af012c019888c878300cc025886c875700cc025888680f300cc0258078874b012c435439b8096222202bc04b00ad0e3e025888486e3012c5d74353809622021a6c033009633ba19cc04b17990c8687c9129021d0c262c1866485e7012c0198a0515be2b1c58d8b3910262bd2178c033064108ae1158b50855b2dec38342438fa6488c183422b96b619ec0e0c1c116b5079e1ac934306a907563c8910323de3ad20e0cb15164e2b4c6be8b0082ef4e7c58a415d8e1e1442067cb71162a2d6c5a88b010cf6139a054c1c1015213dc036864f0ba501b63fa81c10152408415684f7073e03943f781d5019e45ec0ae83e90842103c2c7806d18c219bc06986130ab614445b686df0ffa31144d98b17173e3952036d02109ee19345b6822b0dbe1ff44da89b3138e306c5cf8a6d00d905760e080a920421fbc8bd9489073e03945ca86330c9a004c5b680a903820e7c05880cf036a1fd481082ad09ee3f2c36f8d450efa1b74708924b073502a61cf81c101ca1fbc0da87f5015204e432292af03ce10841218dbe81530e7c0e080e50152103c0ae40e5836a03947b140a9838202a4210815d8fde06d4058839f02ba05da054c7ef00d61fd40e082ad036a075406780b10b1e300c5b580a90ce218cc17887fd13660bcc60d8c4526f24c9a179c9b5136624c460d937915ae2d2458c8b5f148a4c9c2fc831707824d7a054c0cf03aa07043f781b50b1e300c3fa82ad0b7a02c407f855b0fe21c4c71f80a885e31fc48dc42ad8fde06d4058839f02ee2a4407292af0612300c2c7842080e3518403841f7a16607da146c069019a274a121c139038216f40ea80cf016203fc27084f70fe202a46f1824281531d8c025803323721ff44da89bb1366260460d8b9f14b202a418b8b9914ba112405290010ade001471b40a9961e2c344d08ac2814b012c0198913062e2e6452e84491caa3f54800856f1c6e01e405480a511ca24cc6cb83d3052a3b52121c40f09de13cc009845910a60f7c14080d083a304e41cf840f187211740e88d87095606a418181410032032c4e9423585a64bba0e8c40f1d5507061cf81c10c363da20e0cf69073e090c3f782ad0b1e0bcc0e08235180a15442af81b524c619dc03382f10f9a144468993a50cca04640e8878f1c0200747fa41d186720a34a0e84f10da2074406542f1873e090c3f782ad0b1e30140da86770c6615442af917b019e1b7c37b82f10e763c743e0819909610bce1cf82350fde0ab42c781b50cee18cc60285510abe090c8bd80cf081e12b422d80130b0638b43e686df0e760bc62ee8b3b16722cc459988551cd50ab62108243036a02c41cf8f690b2a3d8c0e086310fe2033419f81191cba49c41f24243848650fc7b4429988b2)))) (q (q (q (ReplayFast.packedGroup 6 0x62c0ca83ad0272011c37888c91032045c0b587ed0c6129d6378908494df4c7c8c34a47a0562b7a4b5c78f0fa103e60cb80f892030a1400948498c662122167c67b18fe0b3c52d48ab8bf217dc05085230a3e22023f5c8110fd520063ba8ee08fd723c426447e998763ba2385c599134d1a46411882724ae04e49904615a83634ca003cac902722b5a000c0070002291a195c81722f6364c3c8832a8b5f185c3108a0913291496718878f1b6d14261c186e504121ff45d0908e89a706d41c6840f08ae12b21fec2fd0f7e3ad21d7c303269d0e6628f86150bed0e561d48df2865f0e242c9858d260a4472190c59514463d8a154c305135507ee3818305288a415a0fccacd1b5e2b3a0e4ca7b0e7d06fe0cf844711050696221865c822702fc76183d6821f2e7481540bb80ce3fb2057c0130c9a06da01fc73d1f521f4a011c1ab01d6047200dc01b03dd005619788f91202239c4a886910b7500363f481c9022202bc653801506421c2c40081bf0176043c1cc8dff0046003414c94571fe60424556400d807e0032011c015017629bc011829881771c2c2ca83211bca44bc08980490c9a02ea00ac0af194e205c0e48c2f0fd629e453782990b3206946f2912515d20c441fb8ad116b2005455b8b4f0cf614220d2c1c9015e329c0889291227e3b440578ca7227e0c4453c8a6f0532205c0e487eb27b204449488fcf139623f44e38c2f164a3d7c55b83b1075e164457f41098f52177c50240af902e042453c80af064216543f58113034a19bc33b81b7152251240b3818b20210696190870b100206943f580af0392199463b818d1aca35b47b141a58b2a02240db8df11c963882089c70b0b2a07ec89781f90afe34a2084c0af05320aa419085950e1645fc0118de5225e012405dc6511f3e044c009855d1989008e89281c9072a1c2c400835f037e0c8440b87eb0c2e16646178111021e08c405d8b2115e6280458f8aab061e19ec061880511ce24cc2038409129623e445589070b764a847fd84d30b5e0dc401180d5117e069408440bb8c2e166442b8fc70802272c4e889c7129e23f443b83b1150214945538f7701862de405d85bb07fa16bc268896a872b1c2c40093b1072a043a154c8170fd602bc14c8617039230bc08882a91bca4a445748b251f8e271c8bf83b115fe414c5f543b1861e110c74942a9a24a06fc05782990c2e205c0e48c2f02220aa49488b2514322d3c5688a7507610aa60df80af0532166440b81c9185e2a1c541839508ae0aa41ab8355082637ac9ff89eb04592a1e0df80af0532166440b81c9185e2a0c1ca845705520d5c1aa8411082637ac1f382db1a192a0e57f830f16b2005455b8b4f15a2077c33d8c4f25f52a0601480250b7529fe6ba8b80948f291c26a42f18df60bc2095c12b1162112a4b5c495236d0f16407831f078a139c422863d08951f9e291851f04da255a02dc7e700b51bd624d88e080b72dac02d83211576449483c41fb9bca07ea02dcb6b0e161fa45a98b5d0cf60c842ca8abb0fd606fc061805b1b4a25ac0fc8ad526e22c0c2708bf880b72dac0df870b10020c8455d85950dea003402d85990fd22d4c5ae867b185e2dcc594810f07322c0c43a830f100a4ccc49983eb120e2c5c68380d3197e175461e86330026422c8a28c8b254916de77b85b70a8104de09b83e094e702fc168844a808b29cc0d1403f808a00fa53dc539002529de36e835294e70eac4604a6fa0420032535c2db24011bd65b58f9b0dea1212531c8df0895297e0af8dea938302f4062895692ef28bc4264861936a26cc7378b9f10c1234671c8e27163113e627c8d9e911f0df40ef8c21193d162e1cd88ee84cf13d42c58518830f061c0c7811c84cb09941578266911b1b8459747f5872e379a3e0c5dd16590dd63f88ae084331c3c10c43638dee1e5c04792168657347c8bd42998392016e02d8ca70222298c56487e9167a1fd45048e7f168e0a6458e94110fd62b840ef831106ea222214cc1bf16860a6453b8b3e8533016c65387f51cfe2d1c1fb8a6315921fa459e8483168629ac088832b1e862bda02dc05b14c6043c5a1405b9686016c20991cd09060fa43f58ae112ee297c5a38a6b0222298c56487e9167a0a6425087c1049e319c37a8b3f06560bf411691c315ed0cae33d81df061e0d8c19589c1111e23ec3a988d08f831f0440042998eba164c38587d680b71fac5708a6315921fa459e8b4314f62bdc14c8745111a10dc02d8a6e911b044452f8b470fd62b8453d888d168625dc14c8bb5036626b45319063095e0ba43e38a731eea2cfa14cc11114be2d1c3f58ae114f622344bb8a81053229fa540c11114be2d1c3f58ae114f622345a189771e3a1e3c22d81ad167e12bc1748a7294ff1fac5a1811114be2d1c5708a7b111a06141748a73167e1bd49e94a738fd62b845318ac914f62bdc1b1830f168629cc3f48b3d03be29ac33d820904823a0446a41858fa616342c98185002529ee5a18a7314c62b243f48b3d0fd62b844bb8a5f168e29ac08882a9163a215c7c0874514f611ac2348f1d00261634515824294f736b41ef83e104fe0a145ed8a7b045a0d740c78f1d18a2004a53dc6f50f1e1f3a154c39518fa115c154922892ef06fc52f87e920162d045a3811114c62b2459e8b4314e650ec4bb89cd14f62f8c58e4a7b8fd2) (ReplayFast.packedGroup 6 0x56c1ee4171834e2c7414c8b4510b220d42c1877d0c6605c48ab84671a8a1b7c15f8b430cb22cfca0e87b90dc20c2459e923f17d216542e880f509b2144232cc22121b64c7a15fcb430f2a2a520b8c1a7163a0a645a288590b061df432c876f0fda0afc0b88b3d00262cfc60c819718dd1dbe32c81a7163a0a645a288590efa18cc5a0813f0fda2cf437085dd167e48dc5964659834e2c7414c8b4506f229d20d3c1a716851196172937686730e4c69e41a7834e0ce43de8695168e1194309866f034e18cc32c8b490f3e4eba32cc1a706721a545a384650c260cac233877d05322d1442a829b0cb2351234ac7bd0f7e1dbc5d28a270c5e5232335c2e50332160c0094465834e0ce43df8299168a19ac42a8b490f3e1e749d7801308ca3fe461b466b8656119c0d383390f7a1efc3a28299168a1db432c86791a2619dc7fc948a8cb30ce40d38299168a06cc0d68775263e2a4a19cc1a705322d147068ac906721b9459f931f035a30cc14c8b451c1a2b2419c86e5167e1b7c9b488ec867314b419c8b4706560a645a28a8315c23834564837d0b2a069c3be943f133e18cc5a488551a8914b655782990bc62d1219cc299168a165419c8c05084b178c557433985322d140d38bb9084a0c0c2f185dd155e2cb40da943f067212ba24fc19909010ff66ed9226868b0c141a2433985ca3e52120ce551ff6035419c41fd861e3f520d3cb430482069c0fe8b40834f2d0c12081a704eb165438087cc83f71b94933868310aa25146aa90331b5e060c44b41a7834e2d0c32c824103f62b2414c8b4504ea1b9459f8ec10f8109d614c8b45093e2d1c0d38b430cb209043ba81b3095e0ff45a488550f8e1f2417e87450e2a07ec564832b08ce2a0c5708bfb037a1db44d98b0b0c26306c33a86331b5e2cfc1ef8c771ba6004c6d990a084832cf43e586591686127c5a3832b08ce069c14c8b4515062b842ca8bc51592077c13a89b5137625cc4e388fb000621cca1d8b0b168219ac5a48855109e14b425782e9048229243a2869f1d1a20843f08694949336b43e683df0dee2cfc1048af72452013e027873a8a5b2d0c2ca81b3035a2ed40098ee100d214b4611484f85fa26b454587d28cd7213c5c98eb484eb196424f8b471686069c5418ae105322d1413a8b4925ae3ad459682fd0bc219ac25747cb96860a645a286e7149119665a1859507d22d0c32c87451ff21f2c59e90a70ee91f2e5a187cb14932f1456447cb9686127c5a3832b08ce069c14c8b4515062b8437381df1efe272c411885516924b5c59685e10cf219ae0da8aae8cb30fa45a1849f168e0cac23381a705322d143e687d30dbe129417e8eb51692215462286130cf1127e0d38b430a6e19643e5849f0cd61f2425747cb8cb22d0c5119161106519665a18a270c5a164c3b787d3094a19e229bc537144e18b42c9876f0cea12943e945378102127c5d287c91b85127e2c983c3244e1f2c9b94081944620cc54b8ba4809f0a1413f804f002614b429b8080834f2a0c0d38a9916860a645a2912316922a7c5a3885522f6127c21b8a8315c21f4c3ea87450dbe1db45fd8613136a26cc4e38c1b173e19645f7884108ae18cc57b8675061e40046268dcd036a29244864a9f893e2a645a187d31446458254ec45926a9127e24f8a998b2a2d0a24fc49f05ae2a567ca88ec893f127c33b4a93967a1b8459f4a91860a0e742554a8f8ea20dc2545c1b317691eae7a08fe322461eac0094a878fde2d1a233c1a708ce2a0e14c8b450bba178c59684eb155d119e0d38299168a2c741c28aaf08ce1f02540c67b128a22420d3cae105322d141bf8aaf06ce2bdc1be8ac906f22c740d388ec94f73e5473948ed965a0a642ee8b4491a329fc5a445c98882112a2d0d0af06320d22275d1e901510afe16f82e313d60f7c52f835c82e3160c11087a527460d720a3c299168a13ac5a483bd11a2120ca08814d1a720fac1bc8f2502573164050848f058a124480c85dd121902861f58311125a24ac47e8913065a0f2c98a82cb02fa02840a3812a829b0fac188837913b2275c4ee88fd10e2244c43b8cff065a1ff41e5931509223fa4247823f029a0afc0b888ec89d72d0c1de8299168a0de42e4864f275e2cb427587fd0dbe16842ca82fb011e2b2453cc6e5167d17265a1915114820a645a283790b921ff457b8d011256000c5a38c25167e1b8474245c9937e21dc6808a4115ed168614c8b450bc22abc2ca8cd50faa1e7c9d79133002513ae27585a105322d141bc8b0b06220fac4da88fb065a26fc43b89b31836244c2418b4911a25044320848f09224c540a6861b01423bd22d0cb0b136a000c5a3863313662e7c14c8b4506f2120c5208c2520f62bdc59f8b411a361a0c2e48e9a89d72c2c4da8003168e0a645a2837906220fac47d832d19fe26fc43b89b3173e306c2418a091e4a2d2483d94171682475c57b85a11af6346c6808d15037603740a681b909d6230253ac7ef15c129064268bd7145d0cae1958a408f5b0a5c47e8879212e16ac3e244e985322d1423387fd09d22b2401c8b3f0fe21b8459e44e985322d143fe909d0dca2cf45a184e9167d11c6a44931e88cf0a645a2835f07060db456487ad15ed0eb63f886f1075a29d45fa819518c211c42338797086e29e459a8ab715fe2ba4589925b177d29e63788a7517ea)) (q (ReplayFast.packedGroup 6 0x37dc9dd83d50e79094600681390ec61f7429685330a721ce439a83e707ca4b3c54e87110cd60fa482780131c3a062c23590250c1a05b41ee858504a202dc05c85ff1006175428f45ff8272044413e8aef16aa02b45e94251801a04e43b190b7281e0944401827d0fe509460068b6f0bc6094455d452d8c2204e43b1852d17ba174693f899a8b5f0e1455e452d84fe0f9415c8740802f04e43b1853b1852183c93f88ad0b0609fc9b782b907c63f0c17280168a3f00346bb44e9901a17fa149d2d705261e7c0094167808e1c3c09c8595275e19dc337851b02ce156c31842f18156148c28f82f089170c5c7cc8d1a88f704e401a44738e56292c394414f925a27640a7849318b202fc022446f824a0f3a0e6c1cd2345119e531827288cb3b5c62f442581322c6a1eec16d08690dd6044808713a50d8e6ea806880b73b0c539400d801a016a19ec311024a23c495f432b804a009c19942db994e2c52088c11116e10b66291851f12ad0afe94287410e7a06442be8258852308c437283bb271a3462052c43d0c36122c458837105223c0a002cc59062e029400284fe85370c5424d429988f604f2140d15f03dd06de2279086834f1b745cc407180e2249433140719eb201c20b8cfd50df9051e218831f093500d614c8b450f82051c57b80351ce614b20adc595036d051e5a1814715c2056c14c8b45034e2c742ee85e3165a2abc2ca84e9136a271c3f78b4702e22d244688eef0db62c2a0b8c7ef168e0cac14c8b450bba2cb40d38b1d0bc62abc0ad84e9137e21dc4d98b9f18360db42218bef194a1df47608b3f28fa243480c81810926142484782e9159207fc1d190e882b7069c58e8299168a216c543414785322d140d38b1d06822d0c01a814710b22d2435885dd165a315c90c929e828f2d0c0ad8b47034e2c740a38b0b0b2a00d414c8b450bba178c33b866f165a2abc0d881ab105e45fc2ea89ff1bd6214a0adc1a7163a051c5858299168a0db45a180351412177459688d108860a5c3d68879167e20e468340838b2a0d8a01ac299168a1f045a1815b168e119c14c8b450c9e2d248ab81a7163a216401a863305361b7c0418af71fce32944ec89d713ba21c44e3887702e2100416c41719046123c3a282e90f9d020e14c8b45034e2c743278b4910b205c40418b0b028e2b8496e842481070a6c7ca817101060a645a2923f06ba2b241148a7881070a6c36f864d1f2a05c401a8299168a174419a80831a4a0a0459e8b3f01ea1b94564859509b2057214dc15b168e119c14c8b450c9e2d248ab81a7163a21643268f9502e218cc3fe8d45057e26d47f384472822271c14d8ae11f8e2e5c16d8335050a2d0436e85ae866b096452f83e685b7193c5a4815b22ae0a645a28b4708ce069c58e88590ffa26d44e38ae1172e1d140b88f950c660afc7f394110c9a00d41ae81ff04520b6c59f82590bae4a546b28f5516810a6e0b88f950c9e2d240d38b1d05322d1442c815b08ce18cc15f8fe72822193414d835d06ae0b6c19a8258853705c47ca864f1692069c58e8299168a21640ad915708ce18cc6a282bf1fce504401a85d119162d043bf8f19167d056e53a833d15ee069c58e8299168a193c5a488591f2a05c401a863306f2051c58587ed220e2cf45a08c8d02b61ff46a289b30efe306c59f9397045245d20adc29b043a056a19ec1a7163a0a645a2864f169221647ca8171006a18cc1b684430fde2b840a38b0b0fda441c59e8b4107ea276443c88711b121ff40ff829a82e32d0c54a82d7086e00d40d38b1d05322d140b8847308de2bdc5858317067a2cf42ca9289011e1f4c5648b3f0e8a4d7c820885b150e2b8219ec2d70b2a1c043ea429b85322d1437386e1159247ec59f417185322d1421b8b49034e2c7442c8633152a0664045866502e20a6c8ab884113ae271c4ec8871168e1b7c16b80350b2a1f443a28be305b32b842f184e9155d0a6e36f803505322d143f6912d152505c60d38b1d05322d145a48859086e05c457b836d057e0a6c4d98c1b194a3d4464642bf85322d145a3915718aa2fea0b8c1a7163a0a645a2885905c211a458581471e4a2b844ec90cb10e22abc1c287fc81070a645a286e70dc22b248c28b3e806b160c232803516924ebc3cf8b42806b020c5a18ac9006a069c58e8299168a0e0c42c877d0c6628240ad87ed167a327c6a289bb13661f643ee8c8d0fde260460d878f0f2a3c745708843167e3e540b7888f088a3cfc3618b2d017a15ba0adcac905322d143738e84806b069c58e8299168a0e0c42c877d0c66455c6a286e516862cfc01a88ec8107069c58e8299168a21643be863302b62c2c041941113ba21dc0b88b4708ce0fc48ad848f0e8a0ba45388b4282e3056c5858299168a069c58e8859028e29d20adc2bf02e22bdc319877d034e2c7414c8b4510b23f9c42189d910e2277443b89d71316271c47e8583168232340ad82d9168e0cf459e900b1686343c33e872b263e0fa41358fc0867b0a645a286b706da2164504868d06ea0c26200865d061e3c4216cc1a7163a0a645a288590c661fb43f78b3d16862b8433e879b1c663e5419e429b85322d140d38b1d10b228d20adc299168a069c58e8859106a2cfc3d787b905b20b7c51a81a7163a0a645a288590efa1b8459e87ed14e22d1c3a28775195e2f8c3098ae10536) (ReplayFast.packedGroup 6 0x12660c5849884cb1e342964023808e008c1324803a63e411a132c221008e09923fdc77d0e75182630480348c17182c01a42658dfe30fc132940120ed184630880348fd311ac1ab430ba50e00d2132c22119d609941858d9a8fc304e457447d995ba0e145528e2b0f7e36843ec8add070a2a9471587bf0fc21fa485f47e195be2b743e587b71c561efc3f080348fe7271c7e747e1870a2a9442d87e115de1fa657481678e1e41ac0b347e195ce280c4ec807d008e1f8427091ad15d11f863fd8d1c8fb32b741c28aa50f7e398c50b47cb95da0f541bc8b2886b303bc1cb83588523203c42041ef83862ffa035c1ef00d500ae52e802b13ad003600682908d23003434847c9801a3baa3e3c00d0fd11f0600689bc8f7f003481247bd801a260a3dac00d20511ebe00689a08f5b00344cb4177801a05da3cfc00d1245033e00680ce8f37003499a4795801a3c7a0f4c00d03d11e460068daa822b003408a477b801a4c0a05ac00d01690ed600683b48edf00349464763801a2fc23b0c00d13851d0e0068ee88e7f003474c4739801a4ac2354c00d0d511cde0068b7c8e6b00349d64707801a4d1a36dc00d16fd1aae00692ae8cd7003498c465d801a4c3232cc00d1c451936006918e8c07003492b45ff801a435a2e8c00d1c39172e0068f048b0b00347a64097801a025a1ddc00d077514b60068ad28a2b003450e4489801a2c9a236c00d16c50ede00683b68833003458043dd801a1fca1eac00d16dd0ee60068b36861b003457542dd801a2ae2156c00d16b5095e0068b50845700345ba421f961e360c58641d58bba28120e5c5f70bfa05f475d41c1a3724c6a0c6c00d0455058e3718eae82731e440b181391095058e3fc86b120f504e635887f903aa49ec09c93af227a004a09cc79110921e443fc81d524f6063400682dd027200d40b1879128c62cc42cf87f916b63ca45ae8017259e1d0c3a2851d1ece282c30983dc831b04e46ac8199275e31b416e90e50f6a132c9be4163801a1fe43c8946303aa072c09c80350d6e095c9b2907b002e16540b18b0102ee2cdc5938b1516a2167c33d89330382241c68a83351571058e3c881cb03aa1fe412b936520f616540b186df0dc21f343ea8b53161a2be458f874505d2216c1b6911a82c71e440e581d50ff210dc12b936520f6165400b9463027200d40c689fd162e2c245788b07161a216c2cf836d0cf628d479189b5137626cc4e3893313020c6418d816319b220a43a2875106a61f3424a870f09ca2b0c1a3850882c7095c9b287f9031a2c1c3c89463161241ec0e581d50c26058a0c6c79103aa1fe421b825726ca41ec2ca9463031a2ce458d8af525ce216c186935f0c262b1c6639289275d06363c881cb03aa1fe421b825726ca41eca318139006a167c156861307aa058e1ee800d04ba04e401a859f0b2a10dc33c866f1ef6063490593af02c64a2491183b90e8a27cc00b8419136a087c4b9907f067d106635b90d910b632621eec5950cf219bc0d893af176a488a1eac6130ff216546638679275e488ca2a81b117690ab62ca80170d6e0ab418b83d5163e19ec499890728aa0cd44fd8bc315890f5618b8595002e1adc1b6836b16a619ec530906515aa0cd455d436b90b61c1a156c595002e2c0c579905910b63114156825d066b1c3c826430d802e2ce458d885b06da1c1a13ec12306a5097600691db16020dac59342578f22406a128c9b50d6e0c3c43089651265087e4d98b9f136a328c717830c83971e445de8d4926f5072605c81168297405c9d78087011611b409c8d2b233a0b7c19a41318b1e1452079c00d0b9502de7b480ad801a2da200bc01728be04e4951404f809e1cf2035c0c9016d005e244801700d61ac48bd401782721d8c00b813b015a034414380f30e862edc85d87370a722a74355847e81e704e43b18017027604c2056c1390ec6005c09d81350a7602b430480f302633c7424440f3915a2f02056c1390ec6005c09a860304ba2ed42444017802e04e43b180ad07ca09fc93f8bca815b094409c87630392200c0a583d5001a04e43b182510392200c0a58e1d02220fa4577813101e642ec12b816d0ec2087c2c28b5503a602b44fb413182721d8c0e481cb179204e440181310221072e00681390392200c577876304a2052c70e81cb02220fa43ee83dd1ff209f42ff827f1f122d5405c873f086e02b405b85390ffa034c93a89b300262e7c4f58c4d043d052e09c814a839704e40e488030222072c0a593a8839704e41288763081e0f520e4c00d04a204e43b18b6f03962ca40e4838506f20db455d8aed1606095c29690cc8393003409c81cb1c3a09443b181c907ab105c82784190a6603cc2e841cb84a204e43b18411239a14cc5f985d08393094409c8763039627ac12b852d016e05a46fb93bb07aa11ac0e4452d801a04e43b1825104ae2dbc07380f52699095e5f993ff0a721aaa0e5c00d165235945768b6f07d2094409c87630fb221d4581852d04ae03cc85d806302da1d143b0877b19d22d4c758858503a6072c4fb86e11eea2d722c2c1390ec64ffc9758c5b0c19095e006825716de02dc0698d0710f224b42488105157607bc97b4257801a2dbc09c87630fba2f4c19688f911f62e7c4958349189a123c24881ff01a608ec0ce810315aa2aec08c811704ae09e405b452d82d2))) (q (q (ReplayFast.packedGroup 6 0x11ec312811110660fa421388d10b2e0ee43228a070c1923463f288f70796365c38d8121228a18cc306485190ba1664428485d886e1124920811090a323c44ec87e511ee1d2c3a48817090614543a288d107a60f2c0a4812507d20d4c1b889e110ba21440d3811090a320cc5dc830310a21ce48b348d18fca243c40b84830e8a234408887ef00e20c341dc8de905ba16544cf48d18e36234248bc81723652346478914513b218f431d871b04de2e641eb89df10b9230e34589c089c7166474e88f10d161c7c38e86fb122d10e648a89d9164d07960568b2d0f7e0c3420c82db091210e423684e30ec60f5434680031256275c34c847b0b32000c483874f0d1a0fac20c84390a2a36240ff88d1055a1d0c341820d1d36282c47c80c503ca433a34cc3d50912106428a81110ba20a7481988fd0611138e16d8489165a0c341f587bf083210e40bb91d708da205c27186250fda46d43ca87490e96230c34c81d904e2303c54248c3861a0b6c1968a0b11f2165c48883b90cd6191458e469985b60c341f584390a2a03144e083531d3a166c457891509163be433544e3902e0b6c2448b2d061a0fac3df8419087205dc8eb846d0a2a166446182ad0d061c2c3d6833d141623c49c7897d11f2031448a820f041a2a141e582a10e3646d43a4869913820d4c36184e307ad230e59e82310b320b6c2448b2d061a0fac3df8419087205dc8eb846d0a2a1adc3328111167e095474d88f1271e275c47c8915150a0f2c15088c30e922c9a59fc7ed0f292cf6596830d0fda2cde296859905b612241f591d70832095c3ca905a965b1fc43f78762964f0f341e5812502461c6c1378353108a18ec1eb4b1d82421832564cea30c1907960f288c710c50efe21b84af095606d41db424b8c2218342a8824a844b004c11283bf159113f609e86ef09fa063c0c985da962b51e42444b0b8e06513c3e782e516030b7c1ef4af786024882575c52d055a106410487c908da202c4ac8ae18fe21ef2569c9d70006338a233c2c908cd2b3e3869032950f2a1c16d428185021752564c0d107cd2ae618782db0296106254cc6df0dda2a62557c733155b14743044aa1923250e2193c45707be470c35684ab1b660c9a54fc1410032032a54ccd5505592a567e2846904520eec1aa4a9382760f8232dd20d240e1be4110847d01ee1c44112922b01e9195e32d865700252a2e1bd82dc950f0c44541c7ef06190f461e883cb0246142a390c80b07a21c842744a7982ee451a36dc30d0db61614823852c94e70f2c1e983ed14e529d61f483ce8bf7202c3c287870e3217ec49cc125024624e2539c125089511be405871b08de1b72531c8111262298c29185f694c724c44998f53063a1bea4e9c9b5138e185c4e94a598dda42123f0c7d914b22ba4358866501051f663f0900908f616641868ae50fb22b8c3708a630ffa26d4573847b134e2ba453986b115b529ce1de94171945298e52c87bf282e2ba23eccae514b20c34574813914c61fb43ec8a5915da4f641868add10b62b6c09c8ae70d0611ec408861714960dac65186e5157e178c0b38aa494df24c440884cd134e0c6c16c81ca94c71ac45744a618c2e16644e389312119297e80e921d0f7929661868ae900e2285a331c66301ee4b8a25ec32306fe12f40018aba949716647d38fce86d32dec20c83690a5929261d484b302d2046250ecc6d14dd282e18893408de71bdc3794a09844e1bca170d0cb05c24b724ffcadd0f7e38ac1bf8aab13fe368458d49ff8b7a21824fbc1b10c4e19c2455c4e1258921269598c96900f2044455417b8dc605ea025c8070095072e3f181ca8a4b1bb42924665a82e46ea0cfc8491ae103660cf80d88c07180c9f0404fa176013a1ccc811073118c603194368bcf179c332460f8bce18c200cc5e7003105062f381408a7b179c29e40358c1e00d2306c60d0069034606880348a6b14d401a412f825e00d209ac135006904ee09d80348a5f14bc01a465b8cb600d2325c64b0069191e32380348c8b191401a46278c4e00d2312c6250069188e31180348a7314e401a46578cae00d2295c52b006914ee29d80348a6714cc01a49f38802209640b80171049275640b801719e922ae01288aa90d30cac4344473902211ca1b0c44306c105ee004817a83d30e8c0f4434792f60d1a286c64d0a19072e3ee81ca83fb0d9c0fe45258eb21492432c80b10c90ffe4038f66805300a41ff4639a3ae4a5a10fc21f05b5016e406805a8227203408940d98c72036204dc6f7013505b60b69308910b203c442464990b219224e9c64d27a9017e02f81a490131e3452c41d583aa14521b5c80906d50e662cc8398938300944e040918a920242026d359009902fe40680be93872164a3e4219871a0862440c027110103f637f80fc90d700a443549bda5aa0ee24d0d2d30221249622f8ce6875b24941d64339a60a0ce2133c6f704cd266e37f90f2932f1bfc6cc4983810e3d124b2c389283d255e3cc8e2c8e0b3fe4382422f845e3382378c6f113a9249637f909e8f0320443c04923873a3742085c6f1021523b6387906a85eb019c17a48d18f2e461a456cbd90159225e0378418911f4d24056411582720452430d3db0911213e79482ac8f6f1edc15644bd897a0b6a425d2ff022121269d48110908747642364839a0aa0f523c6ce150221) (ReplayFast.packedGroup 6 0x1252160c47b0222106423681b5055214b45758a99205e04ec32582c089c70c3420c87bd06ca1c0c18282dd1bde2a7490e432d861e1fb41ea874d0e9e11ec088880b0e8a0cc4862832d05ba06d424684e30aab165c1dc86450ce5138e18793c52289123634488c2866311ec088880b077a145447f88f9131e306c5cf884506920d2c31980d30416239c34182ad0dda40bc09d81ad0583116c0cd420b8fbe16742cd86090a3a1ccc7c281c30de907660d2813102fa1d143b186251c9d0696236813108f60444405817d08321d142448737165a0c343df830f034a1d8c12b8795015a18943a4874b10660fa48e4859303b23a5447c8b9f11ce0d2c2cb80d30772080632285d483b30c3c28a835306e222fc47581d90a1e23c449988e7125a241c47c834905820d2a0ecc30f08f604440ec8a8511f223ec5cf88e712560d24100859704160ee41778645005e12320d2c419165a1efc098847b0e6e11b4088868d23660c341878489101614543a7874d0e6a0a740d2801f11fa3a7404f80c510bd081615e8272826302b4102848902fa04c41ea859908da204420c85150fda1ac43f782570f2a044439b830d0f7e1d243a5830f1266239c483892b11f243046838e9506e222fc475833107d20b0686281b905810cc635884190fde0c3424488110b320c3c499890711e623d447388f90f7e04443f68257077a14543a288330c262ee40c8833107a729c429643af8dbe1f3a198c7490e960c3c74a8353115e166440881df0402005493483d283230a9c17b81908583416c24682c105dd08160be813107aa1664236881108321d1420a87ed0fde20cc12b8795015a0c343098bb90c5a1ac418783030222239c4a588f9040a06d416e80c30d364bea102c30f135a12bc9a78013030a10dc5f2835b0efa07968a285d30c6e0ee20d3c41510662ee418183c30fae37bc3e1866d02db26b400941318b3205f41de841908da14543a28151015a1d3c30b81a70222079429684e30262265445783af02da06cc0d6902f055a0824537897d18be13842ca87d70a220c0c4d1416d88da10640be83bd0b320544056874f0c2e069c08881e50a5a04c428a8995115e0ebc27188110e8a1554817816f040a24c442382dd02da0ee431b85f90bee04a438e806082db40bc40b936902d9081646a820482db116c8b885930ce605b4307420589c602b4236841902fa0ef42cc81510e9e185c0d3811103ca14b40988515132a22bc1d787450e3e1554817816f0d6e218c4ad887f0e8e20442ca8ae10dd21f5c174884705ba010ca4487f1287e09141dc830d0c66081418788db066217da423cfcb1037177c1dc455588da10641de85990c2e044429683af0aaa47344d682751a261ee21d7c5150dda2a641568a6f12f904c60d384e3015a07940a8874502860ebc40d806902621c042aac5930fae1f3417e941d0026160c2c085550a2104c62c981ad036a012438084dd04ea1f5c09882fd0b02004a40dc3030f3b165469b43af828602b4271815102fa1d14376902f035a1e741d780688f3b138c05681510dda1d1481781ad03ca185c23687470b32204420c85930fe246c43de830f0812031419688f90cee24644738633254d1c7e056815108da14543a2877d0f921bb481787cf0f9a05bc18185930dba01a40a1899489c7079429681a70222185c236874708321454244881323610f4e16c8ffe83cb069c08880ad02a216640be841908da145438181e507720f4c3e487170fe23f1465d830d0026211c213848887a707941dc80ad02a21c0c0d381110c2e205c0be83d30fe23f1465d8013084e1cdc2e887352151109e3818305035a32149a743d3815a069c30b859902fa0ef42368745055a3834088874f102e106428a84890e6e17448548d4d080a275c4ca88af14dd07960568151034e044423687471022106431b81e507a60ab434191b10c6e166428a830f06c2177c8a2848905ba10dc90e43d3822218dc30b8599102210643f8830d061e177c16e83310bee1c748a28437243a1cda198c6170e9a1d3c2cc88110e8a2584498894f11fa3a7447889d70d16280c4e0881d0661079630b81510b3211b440884190e2e1c643f885f7061a4e244b041a7815a1ac40bec74503ca02b4213876302fa165413a94290f3a4ebc009943f035a300c079417d88da109c1ea874d0e9e05dc16d91d708321454088844902fa185c27189d9087220741fd8b9914ba31644ca87870c7a0f5a0bec111084e0f543b180ad03ca05dc16d91d7083211b43a289df02fa1bb481783d30d121a2c38b871f0e8a1bb4817816f0e9a1d3c346851515a6069c5cc8915103a206c4a788fd066227048d843318dda1a342dd84cf0d6a46c40e983308d97275c00191b087a705bc22485150fca23c447b89d9034e1c6c3659144834f11241e983cb029220740d389948d97192c5ca8b1c82fb277c16d841902221124236842707aa02b40f2817723ae1d1415687c90d064b847dd91450fca20744be88f71b2e0f2c0be826f163a16f4389856b0d960824706852c963b18cc503d43f01e52786210859322e1277e0f28597077219144ef86110c1a188c42e49df8b2e0ee43228a070366189c3394917953214b2468c36505b921762e984cb89963c82428c6450c1a057c503442783ca02b40bb82db23ae10642368745122e095c3ca885d10a2)) (q (ReplayFast.packedGroup 6 0x354a0b846d01aa005424480c70c6608a41dc85970c2604442f38199027a2ee43f682570f2a08b401082db06220c347c380f2827b11b440880150912035409e83d48453184c23d8625079208a408842d180420b6c21e8a63228509f6a0b80d4818f035406389770221079e6fd85cc80c7019c031860e818f079c06387ed07aa005c34683b90c26005424480d508da04f431183c904fa3f1c8d8427d81aa0054244846d002e0f5409e82290c7e190441a8597139627144a7827d05b61e4438b8e9b19c509f62cb85150e8a1d847c4813b00260af413b83d704b2265415a904f061a03142dd84cf19f108a61ea8857106a2ecc16d87611f1204ec009827705ee09641f4877b0efa1f2411482e6827b215c2cb85150c6e2ecc16d8761027a0fa4202899504fa275c498891d0bf109f61688864827b18dc42b81331f922a844e240c783ce0ee42cb8613002a122406a846d0a2a1d8c12b8795282e18945dc87490e9604444088637045a008416d843d14c60c4418f831d13ae211438d87870f0a17ec4b08967129e23dc06383cf08de09f2063c59707de0fb41c7886b089622842dd80d9018d008623688110e961d2400a848901aa14543b0841b0fde3e241ef830d024209ec13b831506263d4c0098961027a063c4a788fd096a0d5c4e0835f0d360082116c81111e225842fc85f702421c648a28437087a3e2416d41e7802a03548298e7302b507963a7863b0c7a01e41eb88e5132a3e142029095018206844e689cf1126263c2fa8732834b1a3458a417d8dda28a2099c63710ae141a00ac01502fa331a00ac13302fa035423687450c2606943128bb90c5e20442cc830303ce0f440d681b50cda0b74040931f03ca12ac1af8391071214b418680c30e02095c0ef801506220b6c4dc8fdd0032050413b822d276e3cd20f2c1ad263e0ab434194170efa044421b8457093a2f9416d8ed90b32204418881e487a306945dc830301aa04cc0be84af077f3e9498241e78fae37bc33681e6834b04cc06a87450ec606941df86ed205e4c140d684ad072651c407943c98c46189c03441a58ec605f406a87450349073e28c858120b9069638085950fae0bf4706943f009209d49df89e2826705f43a2813328b21d8c2ca87010fae129433b413381aa0694a38841101aa1d149df81cf1c1a04ca0e7c45f092e513a099c41101aa06943a281330f9a1f3c2c682fd0942003e007801282671d1406a93bf082250740e783c9034a05f406a87450026399c09983d088231c041e443d185b60b7423682ad0d0614b41f4858d152e19d424c84a3094a0d5c3e98a1b0afa182c2cc8ce301860dec50543c982fa40143b143bf8b1a1d143cc8a230f9a1bb43b141d9835a4c7a0d2ca0702fb035423685150e8a05f43b182570f2a505c3a4874b0222202c3f7830d03b20ee42cb832d07d2105416d831128b61f9447888f511ee06941df80131b0241f416e835f0186282a1dfc80b0c66158c32383d108720f24390432d90662ee4334866714460c0c2c181e7a60a12ba0ecc6451f2a166422f82fd034a457441941a58fde0c3422f82fd25a20b7406183e9082a289c16d8593065a4a6c505417d8e0203543a281bb02fa069400981cf85fa3b720ddc58d0b061f320d2c655283a09d20bed02f26d23604079413381aa1d1422b8e4f0ec604cc0d28a9324520f7c09a81bb00d20c0c13b81850026160c0be41bb88ae06941ef8a930b26082c00986470a5618220d2c14b08ae47342c981cf07ce04ec0d2904b0c8a079c304832d0a56004a0d2c59306ae0d7425084a3065a076433a41338e8a393c06a87630376052c0d281330e060c14492944e834b47342c981a503ce0cb47ca866e865b0bf417187d283cf47348e184a31eb906968e681a505fa1c0464241a5a39a164c0a581e70cea06b425281a483cf473422b81d9094231f452881970dda40ba0ecc593190a1f4c1ad86ed0f71073e8e685930822115c105828b03b2073c0f3835d094603ec0cb867484170bf416f87d283b310441458f95039e19d425191c2837703543a28e4f0ec6115c91483df03760c0c17e828b1b660c9c1ae84a7031e412c0098f95182106ee22b84af036606b400c8457095e06b40d981a503761c043e741bb8116439c16f835d07c605049db41a5830a004c2bb84ec81ab07643f880d482fb15f430441318582004a06ac1a502fa04c40ec87ed07aa02b423d81110e3e10642368745061a0c3c27180d50c46189c8e68069060606ec36f86ed0e060ab42968209077e2f420ddcdef0fae2a749b940d588320c34098847b022206940be81d90fda0f5438f846d0e9e02b440583bd0a2a1d1406a843703760cb416e90c511fe26044c783310b3640bc1568683100a165c1dc86450c1a082c7288c9118bd166e3818916866304ec325860c865b06d4160832d0026192c54986750b264732196c1b505fa3d747b942c18b1a191c33a41bb826211ec088841901aa11442278437061a06940be81d90fda0f54056846d0a2a1d141f48409132a0f5c2b181bb036a26b45498012837706ec0098427035a0edc25641bb88f60bf425583b71f8a2c2a06ac74502fa06940ec81310fda0f5405684e308320c34187847b02221c7c236874f10161454198832d07d220742048d4d12b226544ec887900fa3a741a580d305820b7497d80d50376) (ReplayFast.packedGroup 6 0x158c346846d0d06251436f86091ace1ad40e98b792361071e3a6874f0d0614544c689cb13b2031c84a8d39107e20f42b180770ace265416d85310e6623741358f8504e6096462f81c707d225f447d8f5f19c5038673982dd01c2414c2e984f3002503861ea81110912185c8a785d10e9a1d3c00b86830a2a0af4070863b03ca251c16840e187aa185c2e8868d091251e43bd40a78fda0f5400b82ad09120d0423685150c66193c7ca8645022217443e48daf13b2275c03e89c712621c2c2cc8617260e1e447a985f708d20bc49fb81c505a60b7c1d792b68147005408687ed04fa04442e883b901aa0054033810d0fda0f54114863308da1d343a780170d1a0ab424485150f92080c6d789d7138e425443180a312b614b43758d1d09c24b1407940a387720ab438085950d1a12241a08515045a029c27085df0145029e1188daf13b212244eb89c7212a23f42cb8e530e9a1d3c34683410a2a146402480ff014613943f8830d0e6a161418989c1062a220419940a39b5e275c4e39095132a228c4ec89550b2e394c2e780a3014e111c0704203930201f44ed903b018d028e3a6874f20664ca44ec89d713ba253c03e89c710ee317c84a823b047a080c4ca901f091e226440f80a3000300042dd422d87720ab4341851507e210f469c89d913ae277403e89c710ee1cfc84a831f063a265424a939509ca317c11d823d091d073634681cc8453008466341cd8d9634e2099c6170265063e068860c831339cc829920b0ce5043601080150e8a1d8c419810d011630ac2c1813c821b019c3a280150ec60084419810d01aa505c3dc813d8b2a1f4c3e682b10e1e0c1a086c0d50ec61d14010801501f31654911810d14e21f4c17180f8821b165491182fb05aa03e62ca87ef06ba0d541dd810d0cf1019e00a81890ec604f415a81f30a5a1bb43f8830d0b0a0abc033874501aa063c04381cd0112074c07c83d5004208b4265822904b2182416d86171e6612142e84229810e1bb41ea8489275e08a43e7422d83121d8c09e86ed0e8a035400a818f010e073407c83d5091208b460b42b5827a1d1406a801503121d8c376818f010e073407c83d509120bac116c797045317443cb81110efa022434691b104b20ad20c7d31f208e4534009858d277a1f4209ec1890ec6035411481890ec61d141ea80150fe21cd418686ed0d6a035424480891ace063c6fa9187182e1b6c08885d1044e140c09e87d105b60ba421e80031256123a0c7c1890ec61fc418680f907aa035400a84890efa1e5c2e883cf0da208b416d846b07c2063c1ae422d845a04421e7c189002a1e5c2e881110efa1d143b186ed0d6a02246b387f1061a0f5406a84891a4604f415ac2db045b000c5d1413d810e02240c480f907aa008406a8c7708d613f4304813d077103e60c487630dda0f54010801501aa1d1411687f10d6a10b40a5811104520224043846b056a03e469184fd0dde0ee409e813a81f3140c36880f906b90ad63769047182e4dac28187d0845b06243b180d5056a08b498f82eba08e461c3f89088845b035400a81890ec60ad404381cd0fe208b209ec617027908b6044842d086a1d8493b42298dda01ca0d2c013263e3c620c4c0210e8a20cc00a80d5031216642cb83b90c8a183473994490cea164c8e48850831300843a28833002a11b40c4841b08520ac416d87ed061a095c3ca83d31c8212220c4c5950e8a008406a81890fa61f5c98f86cd272619d40cc90da83131d1400a8021106605f406a81a505f6004c0c48199032e524a0c4c6750312062ca4941a58e8a005437b93f482fb022c2c687990fa61f3415886f9060d00863a2802112ae035401081a5055a11b4175827d0222189400a84890c262ee431687c9045218dc0be83b884531a0c2cc828f102e202c2c685630a2a1d14116835705b647243f791b5061a1d2418a83130452211421b8445088e0f843cf84670242148c5f089911ea508a63418599051e14544ec89d7129e24c411485f7054e148c3e989c10b0216ec2a084cf02ba14b21abc599101610f442289d712620e6453142eb88da0ab4341827d02221f240d2862517720a3c40580210c26005424487450c660d6c15382b10fda095c3a4822913ae211421b843d07be0b6a114c5990a2a24c45318f5305b604841f241a580421d8c17581a50cd208a2175c08b01121e648e541a581aa0054010827d0ec604443e481a485a3353c62f422988da0ab4341827d02221f241ea874d0e9e00542e88763004216342b186130912035428a87010f22031c4a782290fe20c3439a877b215210dc22392cd05a2111438987f505cf177c16e42d19016158c04584890a2a1d1429682eb26d61c4c1eb87d10b2e26542c080c521221442114c6130222202c2b1859911e21fc41ea81110912453c2e8880b061a1cd47e3831506261dec85489cd0c7a11144c784670f3e148c39941a587aa1744088858d0116184c24487450f2205f41dc87011bde08a40d281328453184c1e4895f26d610dc0d290a882fb022465f80ef02b5031e4e589d9159d008606386670c66184c00a848908da14543a280210c8a193c7ca865110221664088817d17720a3c17b87d30efa4c7c1568683045a1fb412b874905a105f63a292230222005406a846d0ec60f542e8817d055a1f246d7879113ae4fdc16f92588043))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ec4789145131e2584226872b08e618641a64259883229e416d4207813a2ddc0d3c633198d035621e880b108a0d5c4eb826d131648f204ec207055a1bdc2ca87150fda1e540d3809d05b6081c1568bb90ee20a3c31286130fae1f34181877d091251c428a80d50771069e3f6809d040e0ab43128bb910162a0c2cc81770e2a1e5447388f911e2263412b841905b6008428a8323054e03f474b81a70efa4c7c0b78472834f1dc43e783c306022cda04ec207055a18942cc8bb90ee218bc3168613101620d438a802123921fb43f782570f2a0c3412c80fd08320c3c478893312c22634483809d0efa0a9c3e781a703210a9e36f86f91d5e14b204ec80b106a1c5401087290e561484291826b009a0f941ef81210282006421b85f9013a0d2431e81c3058e1e7a12ccbb90ee218b48e482ad0dee16544ab87d7054e0962103cbb90ee20a3c2ca895f0a5a0aec54387ed04ae1b8c3bf868310161c540108515077a1fbc1868313062a24144b8897b17ce081c68e8729247a09cc25d86f485772ee43b8859512be14b434186250b32202c38a802111ce25c43f687ef04ae241418640a3855a0bfc16e871500420aec8b285b90a5a108c4198e4f0fda028c18683e905b627a412b42bb855a0bfc2dc80490a5a1654405877f106a1c5401086830a2a18945dc9459144618bc1818771283a16643eb87ed0dbe095c18387b9057a0b9416f82bb03a62fdc4b88c1b12f62f9c4738d1d1e7e1ca491e878109760f147ee82da860f095c2cc880b0efe1c5401086830a2a158c2c08513099e337c5328f57096a05044b88c1b12f62f9c1038d551e7e48f420c83c513720b6a17fc80b0efe1a0c17f8a27055214b49e3859517720c1c18187710dbe1f5a183c1b50c4a458c2cc8393073e10644bf830c85ff06d43168f5c85f3383c1e68b0885e314e430440fb88ae089c1aa835d072603ea0b2c58d18ce2fcc1438165082615ec7c5867485d700746338bf300ca14f2169c62307921084181875f02ea12ca130c70f04c10b46299874082d3185c96040fd8f7e05a43de80fd1c190ae629d873a856f113c3c5820f14cd0ad6001915884d3011c886872e837f06fca2c8c050b1e289a11ec5a71d72126a11dc64b0c11080e29c8631040508b67e990bb0e7614e429d8533153a004c114d1cd026d084e3d18228837f26ac41982ff177106be39d8a2b0a6601a20cacf952379013e09d8f1d009d04363128832803709f400d40fd821a1ef43df835f01fa05a418280470e1e426c15b8268821b043480e88d1061905a68d280ac82bf037c06e879e823b06d43b28059072a20ac67282f91f2a047208fc1b5023e1dca0a1c93f097e173a08fc23d0eee15640df40fd8286057c08f87bd021a050c1b387e115de407411d87bf15d203f48be411f8286047c0afc7592349047e08f8143021a0d9c3f08aef06be1efc80e843708922b6c8d28775035e104c256411f8f7a04340a183670fc251ac80e87bf06be057c8d2401b808e1cbc15c811f0026006c0b48f1a82bf1f845778745060a1da4576885517de275c4e3882307d226920a1c745021a1ef43df830d06ca0b7405687690eea005c1ea82a907d23fe40af82d1104e050c31986170c19050e3a280ad0ed20f5415a884b06be1efc3de823b061a043418783650eea1dac3ac8017060a0b740d7822d0f820aa41f482d1104e314c54e82db0006275c48381430e061454118884516ee1df43e487850f0e0b4c1098f01122a23c474e868b0daa314c0ff8c6d06a205bc0ca81990f3e175406e83b884271e1c13682710e4a3ee430b861f06a622bc4658ef904260d42169c0ad0f7e1ef411d830d021a0d943ba830505ba06bc1548ff90e0619cc524916b05a50b46056876907aa0c3411d87bf0f7a04341b282dd0eea06bc1af830f056a212c3b58759002e0c1411687c118a62a7416d800313ae0aa47fc83e90a2a272c4e289110cd63c04138826f05a221143c2872511e212e42aa42d38b2e0ee2168c30d0f7e04341b282dd0f7a0aa47fc93c4857303b439742b5856a1da405642b58f7e08ec39c87bd06be02b4182876b221d0abe02387090a3508f617f82b9135508ee11d91a5047909f602387090b12379c7108dc8847b02b411dc10d0f7a1efc1af83050e0608ec18683651c8a0b7211dc7bd0f7e0c141af8e45203908b621b84490952473416d42298a721cea101c3c903cb14e40e6c6470c11047608e90610ce5071e7ca8672803742dc00d410d8832043457f41bf977219e2086d01d0f7a1efc52f943f258a29142d840e186460df41324021804202b206ac63706ad029e312860881470e041bd848908460c32007cc1f001d019e5178c56804303542368745002a019c08687ed07aa1d3c05180a71482019c08887c90e8a035400a8021021a1fb42e880a308da0f543a780a71ce60b743a68017055a122407081c700fa079416885150406263c1a081cd037d080e4e689db0e1a20fa0dfc6090a3a1a0c28a82030e66239447082c703860e6c4678079042210141c081be83cb11b406a80150912008403382ad021a1d143f6801707aa028c3a780a71ce60b7408885d10f9203840e3807d11fa1a0c28a81e513ae271c4c59095132a23746a78c5f039a080e7c28aae80ef01dc341856b0ace347462f87331f0a070c1f8843d04220e0411d848e83cb) (ReplayFast.packedGroup 6 0x12d631283658c8a331a17cc04d022a094637b8fca8033013431286450c1a4b6c09a80d1113e006208ac7ed06ca013417c87ef01fa1d6c08a84bf096a249c02687ef136a23ec07e8ca31bbe150c4d98c1b122610e462c88410c6613f41ca902b15ea2cc42cc825089fb1d6c3128833159200c225ac927009a0be41d7880d09690ebe3ad8625075e39ea25ac04d05f21d6c6d487ef01fa045425f89b3183612d421b8dd7177220cc8e483af027a1df49328a03175512fe86c87fd01e61b7c2ca8047039e1f3225ac04d05f21d6c6d4883f0efa28ac5dc8429827a20ca08ac04d05f21fbc07e87150d6e00fc2a184b5136a23ec2148b2b022a2d5458c8aef13ca2b5a214c439085112d63fe84bf0dbe0782214c9b3137e306c5cf887719a231649ed8ca301fa10a41e182c51faa123c56c83eb15e100fe3c7875b1fa628ac5dc88332392164c12786f9007d0be63f682f906cb420449342f9924e01342ca87ef01fa4f6c17c84b513660d9460d862509fa2a6c31c44fd8fde4f6c17c80fd096a0d941ed91b922910d9640680fd1366306c19d83650c6e18ec5028af516621664221825087b7013438785950c4a12dc845866f0c8e004c17d8c870faa472458042f98fde013429a843909fa0f6c17c85dd0aab26f459743db8dee165431284c307b6004c32588c90cea512430642f9936a26cc4898c1b05f229a229ac04d0dee165426183db0026140e07981ab0cee19e44178c7689fb013425fc5950dee0f6c26180130dee16540798047258a06ac28d84f119be19e225bc625066112d63fe84ab8bba22349f942f998360be41b244a390660fa48e4848f0b2615a224cc6451ce5125e6d0837c8847011c5194411901a1ff46a289b5137626cc31d863d134e260460d83131a32270c52d404d8fda0134056437989120ddc2c282dd1b4214b21abc37d1b4238aa05bc0b715650a0e406863b0aca17da0e2c6450ba502de6d08acc809b02dc592804d115a0de41c1838509562ba2026cb4f164a2db405b84bf0f3601341ab8b13087216f43fe89b3137e306c43b8f250c662e545ac81c52032108a0e2c67b0ffa26cc60d883f0f1626d4486859904aa1eea053cb1314322bfc30383172002128a026c0b7009a1e6c24a880d038a1ff405389b30ac618ec60d8d451082324c3be843727f22d6473b8cfb0fde0eec00741c5845612643da40a7814e013405b84950b3220345a785bd0f361ff46a289b5137626cc319863d12e6260460d883f233611143f7843115d2233c49f8b9516b219ec64090a3126612dc6ab81c4814f2d3c50c80b7009a1e6c3be82830ffa029c4da89bb136625cc4398c1b082212d45ac888f1b422b4465e838d15d2077c2db4495892a1d9c24b44b5809a02dc3be8283169e1c5435b87ef19f60f0c5748ad103be3a9a141c6df18e208aa053caff27f21df45a780b7009a1e6c3fe89bb136626fc4c08c1b173e21dc20880a716b21e2c03c83d711de22f425a85e309da068c028828289db124c8528490896b14249af820901a61f7463f93c11d15029e05b804d0e2a1e6c35b80a70fde0f0c40681fd15d1128e364893284231bfc69a41b98372124a0e2c1c5042112763238012809b013425180ad16da1e6c25a8b4f093a08ac3da80392691127624e8b2489c73e545ca449d95d22c4c24e827b183912d63cd8b4f096a12fe11587b5097300e444744b5964a2d84589849d1a7219244ec8aff10e2178c84e84ab956e08bc568449d8d4a12ac4ec8871213a1ff424e8ad089571a9458994352799128e02687ef16da1e6c7b48489141e1e541dc830d05b634e42cb8c4a893b2c941af88ad070a008c55b435989a21e1c4b7404d96da02dc3cd87ef09460d640108b2515d209ec010822b0ffa26cc60d89bb130226d43528d6b16c22d3c5ac849d009a202c3248d4d0fb6270c1188945088e296a1acc0b70fde128c3cd876f0d4a08ac0568b2516c22d3c5748b590c9209ec60c8aff03fe0d6444744a38f3612643da876f00422c94574931b1c5626d424ec8fb12e61ed45b08b4f15a2202c3a5867d03be1f6c93486a110d60314014449989ee2e5460386ff0ca23e542ba85d71f7a4edc07a82df18c60f9a24bc62507da1254322860d05e214ec20d827f0276004c06883df05ca44d2053c645014d12565dc864507da1834299813500d111be4f5801288bf192c00940a78c4a117c8c880a688bf1e943d1843f802604ec3064439901e3e32216c713121a3c947c64429885a0db4214442d95ea2bc44078d8e8853177458492e7101e4002053c625014e14cc29d91c900d2063c09a91be884712443f7925a882305bc05f86450c4a0fb430682f10a6604d4009876525ea01a21f6c645014d0f4e019843087a33bc40598f8285370c4c14d43cf902a04949ba43c7827202b21e2cb0d1552327c3708ac300722c3a1e1c0791c850ebe299804f00690be68eb863716362ccc5848e9f07d610f474d85f305f10e5656f863714250df64ff838519290da6235819a84f70de44ff401980d2472413d801907be1914918853f0c110d9e06981ab022d0d961268a4686af4e9c5b6404da84e2db200cc27b1ac2013400c41cd8a6a07321a8ceb716490cce1b489fb09110c56a0b8b66860f10fc2e442ff8fc60f1c2fc42c790221c5401085150e521f9c39542bb8b32204438a80210a2a)) (q (ReplayFast.packedGroup 6 0x34e42708b85155106965ab8ae50f6e2c3c87087fc824f166442c880d024e276447885dd1c1d049e31c863716662c249bf8b3080530064026802901f22182014c019009a00a407cd0530b2a45fc0098469024e19e407c8ba5105a369a093cbb9105e0f62014c7ef005209ec50b4029801e12ac092800f0fde21642cc801906821ff44d98c1b024e06942ee8b33166200a4929823108210696597902d1405049e56f90bf14050496026862506ca2184092804d0fde003c42c8127038203cc2ee92c5165e2ccc5848b3109c210f4095c6e12651049e31287ef136a26cc4898c1b0c7218cc8eb860d0062048421e8d39262a42fa092c04d003202ee312803b106647242c984b70cde191c07c8012801f00640269471009a00643f788610176003c0938e2b024a4e0c21e824315b5049e0938125087a4f7a093c35f00460df2092c59910b2475c2ee8adf1d3e383c58483eb04aa178c478892b13ae245473084911a72316498a82c5028902ee00787ef0c4a0bec05d864507da39cc30684cb2892176c16080f7034902ee43087ef001e189417d80bb1c56475c42c8031087a285c1f5814d052204ac69c40bb8c4a1be411090470db24c7c265823a801f003ca388860801f02ec3f78125086e081c09382f907762a541aa800f1f2a4dac113858d0f321bbc3e99449105619d217cd1831bf1081e3f780bb024a10dc0be8207142e4fbc121d41900532164406867d27a21b9c0ef8c9f1a4e26d43a5874912e623ec3ed86a109a2270401442078df2411c1108fc5263e1b641ae834327264e947c48bb90ce504960be9471024905f61af837d1c5630fc0758802824b216440685dd140a2cbc5998adf1d3e049456385550dce077c4da89b312e623ec3ed8c1b0d4249a405f883f18b20d62092d04704424c7c2358124824f1be4110903d1451049691a80f281771fbc31284b7263e411c01d8833083647240be93c30b2602ec9e781a504861b3c28286590a5e158201dc4b70c4a2e94416813510a612743064019809a00ec088873700321fb420c87ef061a0c3c07e875b0e2a122412b803f055a19ec09282db08720fac3e3852d040e166447887e528a6122c402833d122a2764613820f0cd60f2c04f8d63024e038c73488e31151081e16d84190fde0c34187875b096a1cfc48a83cb09fa09ac09fc64b1309049612b867b0fde0c34187875b075e36a4406859911e21f944ec890f17860d2c29680d3013e0ee47ca85d4813f203431b88450efa165438787cc807f1d6c3c7803f0e7a1bdc20640198fda00ec2368419022201343ca8019055a1f2404f82db02ee04941dc84b50e16275c1034125901602742cb81a704b1027e01d82ad0222202c026809d08321cdc3f7830d061e027c1dc84b50b32069c8a2409f8076106408882570fde0c342ab852d061e202c39b8597228a18dc1ed40198076095c3ca811108da202c01084190e6e122428a804d0d6e006416d8177013e0ee421585991266239c3f288f1120e23e447b898d0fde0c3407e83eb1d2e4c541e7925508e6049c08ac78509fd027e0bb82db101610642cb893311ce1f94479890711f223dc47a81150fde0c3407e83eb1a0e430474b89e5262a0f2c04f8ef904de385c45941158b2e05dc16d880b0a2a18dc12c83990f0a1e1c539826d0e4e0d342748619024a29da00cc03b04ae1e54088846d1016008420c8737091201343f7830d01fa04541dc80190b320a9c7e541158fde0c3418782570f2a11b440580210b2e0a9c49989071f9a07fc36a877d263e451431b84b68077013408a813f0fde0be425a87ed00762cac5af8aef16aa16641a38b19102a097c26f8ad6868f178c1a38abc8077013408a82f9096a203409f87ef01fa1d6c01d8b1f15e62c8456e85990cf60c3c49989070b2a178c55583470a862f0c562870f12be47d45dc8f95198d0d1e3ad8da902e345fc0ca403b809a045417c84b5101a04fc3f780fd0eb61c541d8854319460d1c0b88af915f619ec01d434790b203f449489b321b21ff42f18559078a39841748a7082e321644068c1b173e05c466893b306921b0435f86bd0b320d1a1d8c859096a20343f780fd0eb636a47ca83b115f22bec37087fd094610dc6eb8bb9198d0ec63ad8da91f2a216425a880d0fde03f422184a30ffa178c2cc8559061e0ec42ea893301a60d2c43c89d9107e1df435c90bb05022aca251c8590eb626cc4df8c1b10ee20fc3be8a2b1772128a0b8c85918362e7c05f817089bf01342f185950e1e2af4962804709de07a428d84df19be0bea29ac77d04e910ae3f786250c8a0fb442e82fb8856293209fc115009a1fb43f780fd027e28945958b55160a2d9c577867d061e0be425a8b5f0b32204437089a711ce23544b888f92352342474a859522fe178c1b88abd10fa0654021860115ae1c3c02392c505f6146c2778c8709bd04fe02687ef0fda045417c8d6b096a203409f85cb2012216458f8af316421664187877f0dc2155c4998ac512fa320427085e3258a2aaa09fc80d1ad603f409f8b1f15e62b745908599061e3f8209fc80d1ad603f429a8af913f22bf457d8ad90b321dfc370813f08221ff431d863d199a349c4da83d70e961d242a080c506a514d64068d6b01fa110c29a87fd0b3215641878933076115663578ae28a6b20344da89b3183620fc2cc9447217d) (ReplayFast.packedGroup 6 0x4940da817104162be20b8c00f024a06d415d8415135a0bec0b8889685f70e4c19342bb801e04940da82bb04162bf215dc125101a070417c80e105750be600782bb012a17746518e0f058f0e4c07242bb801e06d456c820b8726458c9e3412583824feca098125038203e440685e3154a2ac455483110129049600784150bc62a9c0df8595024a26b410581b31749097e12f846c85132bbc5738ad9157e2b6c5e78ae4812b16640ef86e70cfa025212fc2ad0f921a0c15d403b801e105401d810c823f192c08f40d581aa393c2c68793144507060e0805884b701c400741a7834e2b9a051c00f014611b211dc1ad08c212c20e0c5b9001d04be54e84ae823f003c0d686250c1a0ff40978ba480b302b43f787ed00b2003c08f81c1206a197c07941c180b21f8408f80e10f6a003c3d581c115fe2b445b08b59061e08247b481e198ae518c21b877d17a1047e08f80590383266400741bf801e115c7ee41a786fe2ad20c4c657029f0bc421f413f8bc62a9a02ccb6d0fda01640078f692256223a092c0f3023b414c81140f9a7ce099202cc0591ed204fc08e80f9024a1fbc5a78aff16b22b44574867b0b320c3c3f2917f121e03548f18030823b04fc007888f0752011c08e81be827f016408f87ef169e2bfc5b08b5915a2155c574411f801e223c08f81be80b304b409f8f69001e3a2444781b5032a1e9427b8ebd1c2244c492582d50e7a0164257413f825a3da43f780fd0f6a2d3c57f8b6115a22ba4405867d03be0c3c27b81c50b32025206ac00f153a375c7ee8bb901a904f631283ed0c8a0714337854d099504b625c8f68824f1c8c39285a507e60f2a06ac0d51201049600786250c8a18347b0911681f3203424a843881ab003c20a845b10660f840968764801f1fb400740af8a9e14f2033cd170e55003e0078067015e505c05640af801e019c1e3800f0fde1f840338419061e11ec2cc8257004211b43ca8811015e0ab44738971120a14b487780f3015a035405bc595066902be3f780fd0912003c3f0847b0982096c91d843705b602dc1f5881108320c3c2cc85150772122c50585c30b6a1faa033c00f015e505c0338f68815f003c05780bb827243bc7b440af801e43bc05780bb23ae1fbc6518d6b001e1f8413d88351d6603cc7b485951266241c06a83350bba0a2206acfbf001d02ee00786b123323da2057c00f0982096c93d80af016f193ca31871118c102be3f7800f04b6177423d859921ba475c95d87e110c2225c5978e9f07d6416c56386651669027e93d924b003a14f2033c00f18ae4914033921908ea1624057407f9152038a026c6f709ee1b5a01fc67d0e96077434f40198e6e3532007c04d0032003c244811100fe1d6c3f687ef04ae0c3401f82ad0cf602dc16d843906220fac04f813d0b32097c3f2852d184e36847af82dc813f1fbc18682db07d60c4421e8439055a19ec3ad83b90e7e165c48a89d904be0f2c296826b013e04fc27e40b7809a049c03fc00f0222122400c804d08da027406a82ad0f9201fc05d82db034e02da05dc019009a03e40268019001e044406a807f08da027407985950cde19e428181b10bce2e940458583085101fe244807f01760b6a06ac00f02220134236809d003251c407985950dee19e40d581b1263e2e943e640b78b3211b4341843d1016008428a80d5228a211430c831d063e275c4c582c680ff11b415686830f92202c04e80210fde0c3418883eb00fe0fb4322851d1ce61ca416e8cb5131901fe18882ad0d0610f440583b90e7e165c48a898d228a4c54394863302421474305400f80320134007875b0fde1fb403f8b5516562bbc2ee85e3024a0bec59d8abd16be2c6409e8da10b32205412f8ad680ff013400787ed0fde1d6c00c85e303c20bec05b8b1f16422c1c56e89ff10c22aac33d86e10622368456281df027a1664424807e827b18943228189106502de0268019001e07842f185dd0fda1fbc3ad8859027a070411d823104f61ff425f80b71b421b84558413d809a006400785dd03c20bec09e88590872178c3f7875b0e2a26d44d989bf10e223ec4898c1b10ee02fc12989c31d86112c46f814f006210f417c414f90b210e456d8395279610f41ab85950efa15a40a7413d90b21fb43f7875b0c4a20cc09e823b04f612fc32281888477156411d8ade827b26d44d98913183604f217dc04d001e049e3ad8127177220bc13f82be824f1d6c6d4812683c301340078019265a1bdc0f042f986220fac7508cfe84a721649da8b0f15ca1bf441f82c51cc104f621c875b006210f47928d390c661df478686250c1a20cc0908a74824f20cc8e4841d0b263dec33c81ab1e3a04f2007c7ed001e2cac00c804d16aa049c5af85dd167603e48eb8b190fde2bbc26f8ad7195216a412f424389a221ac24d86fb0c3218d47a94127801e006402681258bba51c459d400f8fda003a014c38304a5003e026800f1ad60494014812714022c8c58f8b21160e166437087ef15ba27fc871825512e2234c47c897d1a121ec474b8d1d06e2178c43e88eb1556010c4558ac503be091a093c029024a003c00c804d0fde049c8dc85dd0bc6081c3708b2f034a2ac2103cb31156606964768a7a824f166442c8d6b024e178c0d2823b136a081c5738255162108ee0e084970ff9081e3bf8859137626cc4c08c1b1a3a))) (q (q (ReplayFast.packedGroup 6 0x18b600b886e83f7005c0fd4625802e219a30dc0171361182e00b87ac8133003c04c43b3802e0eca303c0170d01180600b876c85e7003c17945fd802e39222fdc0171fa917e600b86a68bef005c6be45f5802e3afa2f9c00f196117be00b890c8bb7005c4a245d1802e33322e6c0171385172e00b8d8e8b93003c43a45b9802e221a2dbc0171cdd16c600787908b57005c9c745a9802e451228bc0170a2d169e00b8e6c8b4b005c622459d801e3ed20cfc00f033d166e00b8cd08b1f003c887458b802e3cba2c4c00f216915f6007884e8aef005c91e433b802e0cea2bac017146115ce00b89588ad3003c3b1451f801e147a2b2c0170e7d158600b8f228ab3003c3544557801e1c1a2a7c017143d150600b8e8a8a7b005ca15453b801e4a9229cc00f0d5514de00793248a5f003c9644505801e4e02281c0170df913f6007883889d3005c7ff44df801e1742260c017223d12fe00b90948973005c30d4061802e018225bc017200112d600b903a8963005c7a944a5802e2e5a251c00f1f41127600b8e9c892f005c62c4495802e23ca245c01711e111d600b87e488e7005c4734471802e24ca21fc0171aa510e600b8ca4886b003c5104433802e20f2215c017107d10a600b85f8883b005c398441b802e17da20ac0170bf90f3600b83cc8823003c5b243fd802e21121f9c01710810fb60078b0287ab003c1ea43dd801e2ca21edc00f15d90f660078aba879f003c5ae43cb801e2dca1e3c00f16710f160078432877f005c1e543b7802e1cca1d8c00f08690ebe00787788743003c5a94391802e20821bec0170e550d6e00b872886b3005c411434d802e209a1a3c00f15a90d0e0078b16867b005c6d7929513ae3e14a01432d8ea62a3a190c04f07c2214c54e86570a721842162c613278d04be00b86e10ffa26cc60d89bb130204bc4da895d0cf625cc4e3829f137e21dc1629019088e3c8c2c584ec858b005c370867b128a04bc1308079080a23bc6c88c44853f005c3a98823053e1a7a153c0170dc22fec4d98c1b137626044da8855054e0fec64442a7802e271c42a83f90dc219ec4a2895d1122142c81f414d8b2a2f1453e815c814b3c743e687cf0b1a0a9a050c01717f626cc60d885502260d4c2028c8880ab005c1888c2c80a3003c00b8b2914422c5c9c0831107d6053469c8f2518b20284730828909220b1446b88e905de014402a8fe91de60292184c44306110c5637c874502a21e3c82b42fb817e219436e844517dd0be65c98f94859b10dc6e140598366016215dc78f0b2a1bdc1d042a785fa004a149c5950dee1f32144c0171dc5098600b8a8084b7003c5b5421d801e4bda105c1b524be29ea0efc00f002e0f543518b8b0d21070600b85b50b563e9c4f941bf860a2f141c8823b04c208748738f9521e105d61888ab882e3005c706874502d2447c0b1c6450bdd04f630f8c82818b005c2048621018a3cba098c6130c2e0d92097c0170f160b32092c2932446004a027c135176a013a08fc5ab003d04362ca8cc70cf2333c7ca40fb8b661a7206ac79702721bdc2ca808f0faa1f349d782b3174e19ba011c397132e008a051c00f07b90276304853b031d01ee3228b9480b3104c097404d827600ee1988f890791005e00b800f8fda1fbc02c803b001e01ec3ad87f90382013203dc00f0eb60352026c04d28b22ee41818175096612bc967807b09020edc69d943e80f7003c19683be809b1d6c0078833244e164c7ae866f035a333c252835b002500ee00781c1009a14b418682570f2a027423d8625023e0444051803b01fa0dec08682dd144e20b40da8593273204c201dc03b05b618940e0852d08da003c03d8597027a0ee204ec46d00420c340e0852d001e166440881250222027407d837b012904960e0852d001e505c3d5841902c60ab207dc46d1022166401081c10a5a003c051809d00f60b6c20a8e4f0d2a2e940d989ad01f6106415386d30daa13d454e906281f7003c20a8ba5036626b434a8457137206fca388537032603ec6e9407b83be0c4474d88f900f602569e382dc809b013404a410d8c4a003c0868695174a06cc1609305095e14dc17e845e812b1894007813d01034f1c079404d8382013404a808115ae096c9e84095809a2d5412d93ee810301340408125012a2d9c12d9418812b0c3c0e080e110220252092c1c101020384092831515f90496408800f0bc6177409282f90d622c148958b3a824b2a9ca0b8abc81031f84577404d801e070441a804d0b2a178c55181b5278e082ca2c862f1772288c5d283031a261ee491184ae809b0494007804d169a05c45868415119a06d44d6808127dd071e54e8013035a12b20b8cbcf1696082c466404d824a0d0407e880d001e05c40da804d082a26b40e3808128320c3c04a4081801e06d40ca8f950b1a344c04041c7801e06d42b984af0606285c5dc81c6809b003c0928171036a0d044068ca3009a2c442cc8449287e0c8410586330efa35ac8a2404d8682328c0b880fd101a070404a804c8417003c0da93c70b2a1bdc1908bb90d2a3bb2026c67d068203f4406883515b60a242cc8449271e17740ff8adf08e201320b8c341106a003c0e083b7282605c420a86ad0b2a03cc8bf8f95002602045ca941c82e30d0465180fd101a02548aa41258382003c09281b502e2082c5604171801e) (ReplayFast.packedGroup 6 0x263c60d83130aee172c25a842b08ce09ac21b828f07be0f9c09a83b080771d6402782031b521d8401d8012818f00341ea82f50e6a122426f82ad02220c3402880a30b7a19140d7846d00421f2434184a500de273449589d7131e0a24215843306b61114162406f938e262c1c8835b0c262ab2006c0a3001a2d7c0b189271656137c051864500de26d43fe85e300521b7c55e8ad70b2a39cc4fb92c5008e1dd4279881900d20c040f987d1076a0b8c0ca406f87962bbc59589c702622752006c06f142e01bc1ed885515ca014405186450ab22b740d7917d15ce00345fd85e300521b7c5528abf0b2a39cc4fb92c5008e0abc126877509e620646b3814f00d218441f481f3027628dc009400d8d062b7432285bd07b621544fa89b5137626cc4e3898b1302306c25f85cd085610cc6828437049a111c7398713001a159c2b5835b076e317c43181c314ad01be05182f509be01bc06893f30a3e2184063869b03fa03ca063c401136a26ec4d989bf10e2271c4c58981183621dc0ea854f094a27cc2e68289052e152ca0c877f241236bc48d8863132a031c1cd83a50dca233c46e88ef118201dc0d182c283fb165438080b7258a011c3238581103227dc57b806881a30bd426f80a30d1a034459083cf142219142f18ab31ce6501457d829d003e23f42da83091fe227ca068c06f05ea034429d841107ba191426f80a30b2a1c040fe85e300520f641a38e7313ee011c2e483ed10320c3c03486990ae507f61ee86451366306c68283ed1ce6060e2f183d881a3028c02882f500de19142de84df0b2a1c040c18bfb0bc61b940fe840101a20d9455a8aa30c26189c1e4877f029e141c3ba830103e610dc2218445088e1c4c3e886b5154e158ca0e90e70f720b7c26c835d19b603d2068c4010e0216543228e7313ee017c3bf814f08860344560405f942a2bf400f830f00be07020fec7010b2a19145558ac513ee03469628047055e13cc27788191ace01a430881f3027603444c180128307014417a806f0b7a137c1de89b51366271c60d81fd068204c49ad89f3104a047490290331b5e280415e81830cc107f64da89c70a9e26fc43b89b3183626ec4c0898b11f621c419d81fd080212942e68289065617bc38986671076159c2b586832412265423283b683fb26cc60d833b136a271c2a78b9f137626045008af316464c3c18781fd240a48247dd8531041a0d4a1b4c2890e25053e33590a880df014405181af27e6028c02882f5035e137c28f8759040636a402785d50d3601bc10180130c96053a037c69b06d201ba34dcbfb0bba1b94563406f90e20754430829700dd0da64f580130c9606ac07583688bab080c05b80f2829f26d44e3945713e6184c0a741af8eb2013c322860d0c4e0f240d7827f1e3a49d42ea42f580a21564079824ba87e06d49e386470c960f2417a801280a3028c0288b5f079604445778b190006241c4da85950e02092c26f865d165617740148b3b15ae1914739804713ee2c1440c80691af61a660f9830103fe098a125c11102c7092c49340518146014418682ad05b6058c02246958e060c1411d80a4858b159c389404587aa000c4eb892b07ee0c4428a84df091203143d4843d1a720a2424884970f1601120b1c3d507ee0c44156824b02c60ee423680150b2e1a0c2b28a0b1396030c1a682c505b91a4600193de80a3014405185950e021a4426f821d142e4f6405193df000624ac4eb80f310c210f47928d39091e18cc3be82e913ee484a348c6910a3d058e38085950eb202943ce81ad0c960c0c0b14691814621543408337142d1a062ca89d701e650fc9e386330c4e0f2421987750efa3b820b1c3c90ce901462ac816300a1132e83a9033123d014626f864507b6014411885e30a1e39cc1ec41638b2a156426f864527b2132c5728add15b610f40b1917d15ce453c335c8830cd3184c017416395b619a455f86e502c60daa334c0a30eb21c042ca91f50bc62a9496284f30329132e334864506ca07142ea86230c4e132c50d86108cd315649ec84df0c8a1c5433487fd0cd619b4001892b13ae1a04590828904a51a0632c86e5158239cc9fd466d960e2c3c0148ac28cd7156426f86690ffa028c38a93d90b7a00c400189071256275c33585430cda2bec59085f904a519b600189d7125619648898af3051217ba335c5950e021d648fa811c8cd326d44e381310c05156612580a286eb26d44dd89b30006260460d8b0f158607ec588424b8c8a331c12586270ee90cde001803084971914663879d06060f22052c759014908b60fe85f90dba0f5c31d8432803b04ec1ba801d049502be376878f1c621d64116873b13920cdc35a8b89015d143e2e48558823f047c1b0420d8a1e083462f466795ce50944368b2288df27141a6436394560d8a0c2c331009e0794237408b81161e4c0c246658c7a0a4232cc003120e0ad435e90d085ff4db449293f0802f005c6354127802e049a033c01700cd094e00b82528487005c12140a7802e029a15bc017056d096600b82fe82d3005c0b441e7802e079a11ec01704b1018e00b823c801f003c0314077802e01da32bc00f0d31059e00781668cab005c5254635802e2982307c00f0c1d12f600784bc8c63003c3e5418d802e0632212c00f0849001600b800483fb005c0fe462f802e1a42266c0170999)) (q (ReplayFast.packedGroup 6 0x162a020c04507b6010401383dd07d60c4428283cf086a137c00e800d0b32178c10e808d07b219442478491035603b406386e5068e39cc0238479022e36e40cd40458082009c26f800d27b2011456e843d0146165438086171f9e453c4e8877d22fa21dc3ac9031091d0116020802709be00740b7800d0006275c9ec85e300aa01142de86371e4a218202ac00313ae24ac18893d916424ed412986170caa34e439283a6808b000c4eb83111d86185c7e7858b1396273c01280628083009c26f800d15b6520c02093de804f0074013802f124d009e00e80270bba2b7c017c1ad0b2a3022013c01d004e00bc0d685951812147a017c85507ee0c440d685952192302433b861301e618cc0cb858b005602e444b83930231009e0d6859518124f7a00ec01d05b6028c006830d07aa0fdc18882ad02221c0430b8045014a11b401087c904be1a0c2f8401d803a147c00e8a17003a249c00e80a30e0216540178613001a215401385e30101009e42a8701014a03cca1f86330bce50640dd85830e8a2f146ad89c5183636bc1fa81f9012e2c3a00ec0a3005e184c006802716be0f2c5778b1901e20fdc2cc801d09be1954341810916cd00761e583f70e0202945b3868314163a6c06189c5157a0d34a1f8745003a3e52013c0a30e0200bc0068027086a0f6c1e783430622166402a84df07ba14141f5808d0922123c2f1819d05d20f6406386e5068e4b1402384f309de2064009860f02d6108c10b81eb04c5031e2cc83110ffa2f4c4da89b3017a09542db8c1b0d0e139c25c40558b320c441e78701014a14ec20889a712fa26d44eb80550fee10441e785e31a3a0f6427082c7258a14da02ac7fd0bc62e6437280d107b1009e0178613001a21540138ae515b6166402a93d915ba180c2d2914f13961b9435c848b157e178c65181a515490156051859915b627d442a87010c260294573868300aa1b9455f8345060a38340b8860f1ff2328c0d98d4a80ab21545fd86010b4a26ec4d983fb1302306c889891a804f21542de80a3018e0c4400183f71a5e3ccc2c589d70b4a272c4e289cf03a6009c48880df021218e431e85e30c76018c5ab8b21276a19548a7872500a9018e00189d710aa444c21888a707ee0c4479b888b0caa1a1c03141098eb23c7413a40df8006275c42a80df0c8650fc16386332679037e42a86e50cb2034409f81bf27f5034616380e507522b02063c8550146031c0209482818f2c3c38080a5018e2fec2f186e515522b0c1d480e4818f120c42a89b506ea271c6ae8e0c809b271c60d88770996420a017c02f142e013426f802f001a249c07980ff01461c042ca8081018e0d0a040c0a30d224f7c9ec8861125604d421e901f0eb23c74818404d810200be0518595001a00ec26f804d15de0f6c56d8add27b2185c21e8bb3005e17d2026c0a30076137c006804d0cba028ca418311018e4f640018643136a2fec30b85e30caa2aac35c914e809b028c01d84df001a01345af83cb163203c459593d90006185c32a836b120e1aec3728cdd15ae0694582404d814600ec26f800d00820134063c3110e0216541e783dd0a0a0fac2cc808d1cc21244174819d0ce218cc72984110eb23c743e7408d925a24a4438848b18361ff435c8d38809b0034051803b09be010418893d9000626d44eb8bfb009a18cc792843316421ae432a404d80761654338819d1ce6000c49584df0a861244590865915e501061a18b0f13fa2c1c9ec86170b3216941b086e515e20694561403b8b2a3d8c33781b31f2a1dd400ec2fd0f390036051800d0dda031c1ea8515061a0444046807b009a058c09883b909120b743258041083200ec00e408d818e0c34051800d011a0f5416d800312560444376807b0b2a0ee406f86130792177c16e80d1091216c421e901f0efa0ba491040df80f6192c08883d502160b74084913b09110236063830d0146003498f83d505b6000c4eb892b120e0fdc08886ed0d6e1a3478983b923fa106422493c91caa434416e80df01a2137c244859b0cae125c04683c2821716541ea800313ae24ac08880d109be122421e8f25245e00be319802e818f028c00680c702c604c409d864b0112028c02685950662188c31383c90eea18440b680490576042c29f416d8dda0c040f9896b1ace1ad2098c163263e0134376859502620f2491082f706024dac2618a1c826316540b68049021604c20b6d19f234e191c0e6821b031d058e0268163035604ec32580890dda165437889f70ce21dd431183c91f1211ac0b6896b0a7e18420b6c2b10321058e2ca86f10263130c098414fa58a13d48cf404d829e116c026414f8dda4c7c0a781b302c5053e376931f029e058e3ba87cd0f9e164c876414f8c4e104c160816c828b0d148e682a882631bb450e8224818f031c0988926818f0034063807b142d031e098851f0262003406384df01464f6407980ff0dda165409a875904260aec4b58fc50602004c1e4864b257104d69ef80031256275c4309419087a39842488d390f0e125c17481450efa417c849413180f60032063c07b018e147a068c595287e4f1c325862707924c7c40040c780f6028c42a83370d010146376840d1c6100360518051077a00341ea8515061a044415682f509be122406383b90b2e0d8420c803b08da00843e48683094a272c4e689c50aca) (ReplayFast.packedGroup 6 0x7c00680f301fe014426f8543010200ac1ea830d09123fcc1dc402b843a328c01586370c7a18ec4308897140a2c2456f8425053a0ad405e887909fd0146051801d00a2008c006801f0102328c2cc943f278e18cc309805f07aa145418682db0832005423683f7000611241a684c913ae1fac4e2849d07fa1a2c4888919024d017e28f802b90aa225c2ee8b0900562b7a011c01f01e6008c02f801d01461bb403185950a4a1bc403980eb08d60a62031cc7b17060e5c6c68d9a8047007c07980ff003e017c040801d001a028c2ca80230a4a018c03580308103249c088406b89be007c051801d0dda00341ca851f27b204d424483b9087a3fca031c9d7138e147c30b860280bf028c00e8059003e03ca02cc1b50726497c02c808906710166376931f00261b5460b858d044e13ec3e680e70eea032408c4027a4ca280c5cc8b08803f007400f86511729007e19480a2803b0034051801d003e0f541868111004e137c244873500b21d6402f83b90c6e167c30b8133260e1df44e2873b1232147420d405f855a14541ea859906c210643ac8da902390166156851507aa11b401087c90d0612944e689c5131e306c2bb878106b602fc6d790330592148c2f48431053617c2013c01f003a003405180270075011678e873a807703cc38085950772167c1568111061a4f1ca1f81b5028a00ec22d819300b211b401087c9283a1a0c3e68ff90089016622d87010eb24ffc28086b509ba1364114403ba87e4f1c38085950772167c0888637055a02942f3846d00421f240dd857f0d061dd47fc851102c2133c01d89d707fa10dc022c70507c60e4c1358419061e019a01dc3d50c2e25344e3870b0b760c941a64029973a10ca00fc01f007600340518a1709be249c28f93f310c200a49838c430d3500a62cc9307139603cc2ee8879004a28143e28af4804b1c042ca80b7258a011c1cb8581103234c403481b104f9007e01d84df001a028c00f802916be0f2c5778b2b08020f2c2ca87010c2e16942f186e5157a009456b4029803e00a4a3986428053028c3808595003e00ec26f801d001a00a402c9473008a143a02cc025030500a600f802928e62672022c3bb00a900a6051801f0076137c006802908020114a3986170b4a178c02c405581ee1fa2022c7010b2a009482985990bc627b41b08aa6804b19440d580ed008e19c40078024805319442f1910b1555009640c85c7022d007e01d801f16be0f2c5778b2b0802137c00680a30c2e4c1c2f185a513962af437288fd15ae04240d28b67160a067c341830f0381007e01d84df003a0ef4006801f13ea0f6c5728add0c2e16640128abf0dca00a42d28601136a26cc2018405129a24c460d85cd1d8602fc050844b0a92151445884e90b750096051801f00762b9408490bf15ce4554341800d014616641ed861715ba27d42ca84df034a4b141578ad9049a13842678d0525c242a44978caf13b20c6c18c840310c6126c16c88b6803f028c38085950076137c00e800d003e190c02283bb0092146427984ef0026015428780a3004a178c5fd80598dca2a8a02aca3f148501160c181090462185c2cc85e315562ad44f68401260e1dfc1b089cb138a42a447e807d183611142238ec31b5e10c431988cf0ba613846208c5e803f028c380803b09be0074006801f008a28441e78b21159a185c2cc93071026271457d891901de32fc00984690bae0d7473984ef05c6088c16a86330f9e10a43ba812100d50116051800d0076007c26f801d008a0d1c28786e501de32fc009846906ba39cc0ff82e30c66441c2c440458146003401d801f09be00742cc802517f61b9456289f1260e0d844e28ac1183603bc65f801308d20d7473982e30c66441c0fc40258c2e0ef44da89bb1366271c4c08c1b13aa2b140fd810926b5007e07f87010b2a16f426f8231034a4b1427084f300260af4022802516ae28441e78b21280a2bec30b8401053a0c3c00f85f5215221e405e81730229009626f80250b920fb4208859920660c3c341848b13b1009630b8055004a27e42ba8a0080ab166402a930700be0d844e589c50d0601f42458c1b18be0c4c76180bf14b501562cc8b2315e61a0c18780c5091611d40b489d9121e08b44ca40458eb247d201dc03b124e009e051800d004e007201dc01d001a028c01d851f004f00bc013403b81460074006803b005e4fcc017845b0146109c0d688550e021a6c4da89c71f9e45e41f48745095e09d4181941d1b5a04dc0fa84d90d6900ee01393f3004e1c04052885509060ef430b803b0d3626d44dd89b3138e260460d91790e8a14d45018b3303f62b1a01dc3451c1a0c145e291cd0e8a1dd43be82cd195d009e380803b004e011402480e5008247342508214808b00ec38085950a322064279860f00260bf402c4041a87e06d44d68f94804f00ec1a28305178a183c0d98d1300b10076006801d004e0f5428a830d02220ab416d831100060fdc483892b13ae010426f84891a7210f4444878b091e40ac7ec8113077223a417790530e8501060138111003a00340d682db07aa0c34001890706220ab4044802f0772177c16e93c7287e02dc0078197033214b472b841907260464256816b0789009e00e800d004e137c0208b5f07962bbc58c80f116564f6400189b500522b5c32e89270c2e06ac07680470392)))) (q (q (q (ReplayFast.packedGroup 6 0x7141008f1d09e613bc89a80f48143023426f867b0dc21ff44dd89811366306c31589b512e6271c14f8ca112ba2c1c0508499290502360468b4f00020e2410588cc811b02f40008389011a14e442a80b8818700bc81140bd96b200041c4820b0c8502360008389011a2db405cc20b0d8902be000832f071208ec05140a58cf61b843fe89b512e633dc03b40a38e8a50bc0a8408d8dc21ff44da89731942257401882a7093201dc046888e81270004829909903890236000815107120b4c08640778dc21ff44da89730cf6271c14f89b306b246841fd84d106a616b40f3401f87e21b8457d8ab3062e007c483892b1caa040c248401f87e2271c48988d921060f3434785ed08e1001604b82a71d862be497683170892434400285b70481006e58789fd163204bc58640038646000600080ad00023da405180030002302c9a44003800202b4000800304b5003687b8194800700045ac80a5012616f400187d90802003400d87bf08f600042ab8a1915fe4c1c30b85e3061e272c2d285750caa21e405e86850d0e1aec27383492162229422080e2801b00040568093000600042f19245156d000e00080ad00022db4001801b001a007c0008b5914322c9408f8afe800700045b6800104b6000400d9007003e024c000801b0aae2d64001888f1b424cc2001c00100362c942008a1916b2028c34683410aae26d44dd89b3137e21c44e388fb1316000c4c08c1b10ee0a7425f930713aa129458985cd051210dc24c861f156e02345bc886908660a8446588dd07ae01dc48f40a58002006c59240998c8a0c2a00dc001003602b204bc44d0cc9006e00d809380023da200dc0012692006c60580a2804b39dc7b4401b8002096c00d8001111d006e0008f69000200945ac8539248a17ac03180fd15fe328c5b0801b15a21b9410481e08037006c051408d8efa1a948838bb7010300ec035c27f0791018e22e8c5680770cc40f28012804b0004447800116b22ba401d80e1266226cc5cf89bb130200941de8ad10dca26d450c848300c62db423d865f08ba2bfc62b830f04124d7c59a85b7216221ec2e280dd0b7e05fc6e685170936248422a406381fe00045ac8ae90076038499889b3173e306c4dd898110e6009456886e50906018c57f820903b606dc2fc85a708621d5443f80430489018e80a8f6880b319042268290807700040518f690037000444783a9036a1c2400d8268804b2d645898ad10dca06f200fc00115d1003612d8001800203f400686b7003e18c4012830d09121b6c2c283770efa1e3c3cb931f0a5a17fc16e8021022248d4235915b05b50096000801f01fa05f4006401f801a000407e922504ca007c9f38a8b0619007e00080fd001a0164051400d800203f4006847b02721f840a5801f0c6209ec3db84890e6a11b401082db06ee1a0c16e92450772167c74d8062803f003400093bf01f9003600080fd06be007c186800d05ba0dec1bb852d09120c1405183450e0638343ba858f03664c146d884b2801b003400f830d000203f401d85850a5a0094051403b800203f41af80a3001a007c1dc82ad061a0f549e386130b2e00ec16d83f700d611b401086831d3611ba035c701287e41f4052403b8146007c006803b0495007e00f800d142d007e000837f01c209ec00f8ab3157a00041bf80e104f6007c1ec830501fa0d7c42a80a30d2a0d140d3806b097a275c81984370b1e3832035c4570125007e182800101fa487415481b5260a163468986791ff21f4a00ecd811e39003600080fd003a0c341bc830d000203f41af820b05ba0dec006852c803b00041af801d01fa082c07c800d81461654706800d037e1acc0ae401d86ae03f2006c4ef09e64c1400840018002028c00686ed0909003600e83d5001a1cd40008139004211b43f0817508f60ab4341801f0772167c2398063938a18ba00ec01d00021e5c52c80a280bf1e5c0418595075a023c75a401d803e147c00f80f300021ac42ca805f003e000400687e1027211ec00e83350ca626a202fc01f001a00043f0813908f6028c0a58025003b0074028c85b10c100769ec87f3136a19b41889419003a4fca015c59502b630240c58c568047414c0ad401fa1de000200ec6830ca900360068001002f03cc00ac1b50b2a4f1ca1f899f1ff2194c9d78e0925f900360388001803e02040008023003e003400a83d5061a12241dc87371fe5005600084df0046007c00e800d043a03cc30b8861112e1774221809915be0bcc21f80b9029e011c1b34001803e020400f80f30056008c006801f0b32007435b80a30d1a05140578051061a106400a852d08da0f5418783b90c6e017c30b851501fe120ca1f800111aa241c4a989d700c61a24345806b07fa0d2c00b878702bd01ae3458689077218dc1ea8437106e1144227806b0ac614842f3841b0326258c47a898f139e1cb41a6826b28cd01ae0af81430861018e1ea86170a2a122c24a8961139625441cc841b069a148c20484070736015c1c788ef130e24ec43f86e909aa010c2dd8807048d000630b830f129a271c49884cd08e20d341cc841b0812101c246800105b1017e30b83ff02d21c8c54640518a3e21540da8599112e50647b1943f0c2618cc2ee8a0515be0c3c02880c5120e275c219822d132a0ffc391816880a3271c49884711ab61c7420d402b8046) (ReplayFast.packedGroup 6 0x2bc84189cb10f221c468d85c30aa902be26f886127be420c89b80ae818f000400280b5000a025c06282bb010e150c26f85950dee445400d815101a2150c26f815110c2225c06393df0c260dac88d878d05d234b465740d18c2e35fc30089cb138a1e344388c1b20561552063c00510c2225c063867103564c7c3e882e922364f7a063c64b263e1f44174911b21fd031600080050dee031406380b5019300042ca87f10746011c78a851b0aba0eba063c001018a00145da84db016903160008005016a02a600085950dee0e8c02392c522a6099c27880a901962952057c9cb16aa21c44d040a9a63e47cc00940878002001405a8001000a025c05484df0b2a1bdc1c680731412021c0d58f8701d610dc6c281190ce2032c30984f10de23a1c36981510efa1804657878c81530004110838b0de5025e0008005012e02a405a40a78dee4c7c8178d9d09460bf41818069002615742c340a5835a192c33940a180022f140ec8c9c812f0014000809b0169005e00086f70712282474384c300e613c401e8964800b005c002825a811b048c30c83ef2085001600087f1002e001423d822b011a19340154037806e0002046c00500ee005c4474077800202a401bc0b1006d00c63fe8c431b7500ae4e987fc802f00c403b80170056001203bc031079e01dc1a3801707ba001409c84110d060d0c23d808d07da16642fb408da48a147a03bc031002e001403b802b80560f642f083c680ef00043f8800500b3165438792c5008e4a2428d84c7275e4ce2018c01b0002001409c8151002e00c436f91b90b2a35cc9d780590dc215f45878b2121060fc44e888770cee067424893e90432008c98540598002165409c8151161a2c7c42d908307e2274443b8677033a124477e821900464b62018c005002e00c4028c0f30057193c0154031800a005c01889b50ffa216c430924500a100c60028139002e35ac23d803100a2166423885dd25cd014632789a90c9e04e423d8595198e30cc0078ba703560492018c9c702a211ec922803100a21804841859c802f0014038801680a70fec1a6404d887641ca00fc0cb02350016002801b8fe20002002c0050a3e0014493800527de00149f9801b09be001433d86e117f626d44dd89b3137e25cc4e38981183621dc650829f0c56176c9ef82a7009a016400f8260809b2c6c1f8843d051210b200dc01b000a147a00dc01b10aa0014493401b8002001400d804d165e1784052404d800a249c00d80c7009a006c37087fd136a25cc65082a7012d013600d80c70036001433d86e10ffa26d44dd89b312e6271c4c08c1b19420a7c2ed8097009a016400f8890809b023457a401b800a4fbc00293f3000a249c37087fd136a25cc6508031000a3da400086e10ffa26d44e3895d054e01dc0a88389015e0bf4169801b003f18841fd8824803726cc60d867b1376260437085db136a25744b989c7053e142c13083f302de18cc1788012800b014c00284df003600042f1806d07b1006e00284df00a6215400085e300da2af2002c053014e02842a1800516962d5458f8b0d141a01345a786df237200042f180d11561001602980a70142150c0028b5f16322cac582867b0dc20fc418b86550ffa26d44d989bf0ac225cc4e3891300c22e7c43b829f1a220efc1e681ef1c4900160008053014e02842a1801b000a284457d8b21018a1b7c11591b90b2a032400f80d183d24b12064cb2107e216f4322808d138a24a444d86690921001602980a70142006c2a185bd0dc22fec4da89b312e6306c5cf8ca1000a02340628af28037150c58789fd160e2bc4370801b17f6240c1048509136a26ec4d98561043e260460d8b9f04c2060434940a780a616f41e7834307960e841f6867b0dc20c5c3fe89b5136611c42cc808c8143014c05080010bc602960368ab0811b112418b8c1b173e023452e40a180a6029c5af8a2516322c1433d86e1014a0c5c3fe89b516da11c42cc80a0814f014c05380c78002178c0368ab2811b17ec24b808c814f014c33d86e117f626d44dd89b31302306c5cf85db018e03249f680a681931b845fd89b512e632844ae82a7014201da063c053012d02f60008645036a0e7c16986728143000432281510b2a00bc08686770146129c16940978002178c0368aa8811b12dc38940538002023402984df014214e2029c08d07420f3c370867b07960d0c21a87fd136a26ec4d989731302306c88985db018e0f74282825b1a7214ec02991a109a202e42cc80970c0e051c23840b981720d943138bb480a7000c1d083cf0dc21ff44d98c1b1a7214ec819867b137626042ed9113137e21dc4da894d12e610d483a80bd0b32025c089860708e2112c44e8993063e139c3ab84d100a6151c7e840c784b60004050c3890416060a046c001011a137c0508b4b16aa2c7c5868a0d270601348dc822f119901363fe836b136a26cc4df85610c3e0132050c08d01422d7c58c8b2b0dc20dac309861706ca2db2050c08d09be16f40508a11161e2c849da80c5045646e42f18206818b0fc43fe836b136a26cc4df85610c3e271c60d887707f23c9469c8289149e123a050c08d09be16f433d86e10ffa26d44dd89b3137e25cc4ae8981183621dc650862b0bb60284153807702a203145929387262e0da2062c2a70dc21ff44da895d00ee02f63a280b9a0a6)) (q (ReplayFast.packedGroup 6 0x1422028c02b13f601dc88a86f7112e02240288601013f1d1415d8150811317748e240518c2600ac43084430b2a2fec4da89b3137e25cc4e3898b18362e7c43b8439085618cc3be867113ee06742488493103e0ba43e88bb5283201449f7407793f600148dc90d9136a25cc4e38077104a0ecc1f48081809e214c04083e480ef00043098077006b013c01a4077a58e05446b580fa80d7001400f802b09be12640738861007601ac493403b80760002035c005237243644da89bb136625cc4e38981183601dc41283b307d2013c0c2806b07c901de65093f3000a184c0c281511ad650641ac85db2066100c22385b880771bdc01d4051800619f41c88157000a0ef47058a650a8e0a7c02b839b0816252447284430872192422985a10f0e09cc20e403b80e611ac7c3401f8002001402883a10746011c387859509b64b1401d8f150a3601a42638411043a10bc2ae905101d2007a028c02b09be014403b85dd01da2cea03bc70f0b2a011c28d92c5098e337c000870f0746011c78a84db00d2165428d855d258a131c01e8219005603b407b88611c02225c0e78bfb0ce2110c3e889bf033a0ba4980403b80020f2c01584df043200f496285c9079e13840954035806a00ec29989e680db19143044051807a03b425540378002013c14391bf209e1d74168402b80021fc4002802b013e00dc000839f081e11ec61c845d1fb6397411a833f095203340d48a9e806f000401b800480570004002802b03a200de269806c80570004002839f0555009e000840f064100160029349004e00ac02880058056009c002803713f6491407340378056001401b88ad000a00dc01580f101ed00de000802702ce0222015c0270056001401b8e1b277e011201bc077004d00ae002802b013e02143148026805700dc01580f2806f00040138ea9186a00141af84632172198a015c037004f0014013802b01422c941c18ad08143001401580a1004e0d42050c02b004e00144568001004e02261178f68805700ac0138005008a000401385dd09d62cd2022cab7070e2b42015c027013e4d22013c0270056011400289fb04ba00f600086f909b602a45da80c8804f00040158005014602240158045000a0d7c0589353007a2154000801b062a02847068bc507d210842af877d263e0d6401380a48163000418286f9243a25b421085931b8e085498f81990cdd029e00080cb22820462013ccad004d02261288044807b0fb41b983d88057001401e835f008a00ac49b80e68057000401e8045000a0d7c04486151cca0b8423e8d8501de311c01540898cb6000201ec001008a02c405a40178002005c053808908c2259488e803d09ae13c44f740b18136011602280b101ea001407bc89706da218207ac00501e309744fd80ed80024b1438781e881630114002835f016218542c880e681d718cc4fb40e78bba4702058c001008a001405883dd070a08641ec40b18162038607980df84320002058c0010fe200040028045045e02c40708001000a011411780df0162137c073800501be08c41a084df1d1e0e145548ab1087a0fc433d861721524f9432a8bb30f12272c18e86330c7a01f46a782ce81cf0004002822f016200041179053038a02e481184e1108628e48ff40e18dc22ac41c28b1e81bf16bc59540b195660e14590405f87ba0e0c1a34045808a060c022800109d6147a022c001000a02c405180df01c2017c0588927278e184c00d81b5186618cc002835f0b3221540228d5b07fe4f7c4e589c50a3a306c48c83f3086e096425687050916039c6b540458c260d7c0da87450be6038c2a880e7095a118402240e787d21fec28340e38002108488e860f260a03349c28e5d067d038600080b1000a028c002835f01ba037e02f80f281bb000419781b524be034433a862307921084181815481a3191c22f40c795660dcc57d40c5800210846a18c9d26760b9465540b180be02be079809f8162000202fc001000a017c04f80a380da386a04fc05f000a0d7c049801b010f00048958049005e42648c98087001e156c210860f03ee08ca043c001005e426489580492326331c6658f95260a3c5c88e84d71485017e000800506be1fc402f808700f64d4c42a80978c2e0c142ca8bc5005e3834051877d005232bc31984370e0a331a03dc001036a48744b6807b03321204210859318d23d72043c05f000a0d7c000864500f608040178cc71c1a46348cb83c880f700044f0896c80bf0c14002835f004b08ec4929022800b009412d8025000a094410e40538c3a014a015c00125ba432c1138c6d01964d12012c0010fe2017c0028025025a1ed2012c07b02a200ac23d805f004a020e326808280f700ac012805f000a3da43d0847b09ee31d467d8ebd0b4629ac327873d24a2154c04f402b812e0004002802b00be009432684f7010e1ff405a86df0ffd00ae03d805f004a193400280af0f6a00aa057c0010716084203dc07b012f017c7b4407b80f60012012c005004a000403b80b4811f1ed430040878a722db44d98b9f183600145898a6d15fd00960008005016a0004012806c8107185c3004025800a009402fc001000a1bdc2ca8097010e04e43cb808300be023c14987d513364ebc75a82b308ee062c5d38672810f000400280b50002025c04380c5000a031c88a87450fe2137c430889727be) (ReplayFast.packedGroup 6 0x11b401087c9006e0ee42b28597131a276430580670b520d6c4b8826d04e209bc31f8885118a24d40658feb0d4500de0188645178a331c31180c4806b00c40578091000201ec32291170c1900c606980dd012603ca015c0030a2900161ea8003800a000a013c5cb0db9000e00d800300861b8402740038036000a003c03501520202001c003000e060a006c16505d5000e0018005800e02d2001c00500060034013802b0c9a117408a9123109a160c16f87b28057001c002800314fe03ca013c007000a04e4326806317210036015800308f600340038005027205440a58e1b00a1000e0068005077a00dc0a88d6b007214e45a7803f0062186c86c8157136a26ec4d98973138e262c4c08c1b19420a7c34e854700060d4c4a08b6d0d4a14f4013845317da2d8201fc007008900e6035803702a2003400380f300aa00fc42a8039188645e2013c02705f62d5a035c03702a2003400380f306ca184c01f88550c3618540498e1a807f001c3624037800e4d2400380f3006e00fc02ac4df001a001c30a86170b4a186c15190d9136a25cc65089b3183626ec4c08e8f080a010c02780270d89013e00386428087001c466403f800a013c04c80a912d100e600390d906be021c70d4037800a007c0614027817e0982006c007000a003423d8027007205440a5825d010600dc006403981760032015c007111d009e0028007014a0244081845d0166045407c80c9014226646c59122801b001c079800d09be08c4003802704ba4b7c4da89731942137c0038e8f0bc62af4558812f1565009e00280118112442402a9022801b001c0798007001a2154362400d8122001c00685e3157a025c55b400d890600340138007269200146b58151000e004499780c700560e444e5897500fa1a74267814c8057001404880a5000e184c073864500da0cc435681b30c1a004c059852b01f9009e6b58151000a0ef43fe8601136a188430f8973138e262c650835900060a7c14a8b4b16aa2d3494e8576802302440528457287a442485c80f7051500360488005014a007c006853901ce0c140e381b3176a022a006c005001a02440038011004e185c3008085012e4d4a013c005003e001c0138189010a184c300401f88b20a1408a4011800e1d142f18e0d156d003604880a500aa03d417f845701de0044914910909f205042ad8188800f007c12d811b0036001c01f802b001a185c047400d80720032015c00d003e00143a2852f1fa6138a006c0070056007c2ab803f001a185c11588ad0c01003600f822b007e001c0158557000a185c03589fb0b4a0fa40218b6d0c9e37740064043803e00ac2ab804280d7007c2978745000a01dc327806b008e0a0485d87a728ba4d940c393fe80ef007c5b6801f007e2bfc002852f0e8a08ac0158557164a110c51a89b31836150421586330efa42ec140403f80ee0012003c645172a0014015801f023a12642ab822b15fe001c5c38600800f007c24c847b15fe08ac0158645000a155c309862100da0cc4339866f036215342b880f100d2004c13b83df24e60b5c5928a35136a26cc60d811f013a143401f8006813b02740518278823f01ac0509168823b11ec3a2852f013209fc05482be811f00ac00f855713f6023a08dc01f1ed10006169800082332a44000411789a6000208acfdb0001042e14680008213447400041039872000205ac0b5000103f6491800081f7136c00040f9a3560002001c003081503de20f800081eb26bc00040f1a09e0002077c249000103a6001889481cf327400040d387120002066c0cd0001032e00181e281930cfc00040a9882e0002052c40f0001028e0f68000814307c40004091873a0002044c38b000101fe1c6800080d70e8c000405f873e0002028c6170c35007e00f80378d62001201ac3c90069007e00d80510056137c1d0801f00be0d1c64f89b3183626d41e584fd07ba03fc03585c907da125c1f98037017e087431b9115079e173433d85090756018403f40378056017c1a38c9f1366306c1f9863308561df40358595137626044fb8037222a147a01bc00107da0d1c01583dd000a0f3c29b8509006e2ed402782b901a64332035c00500ee147a028c01f0056137c00283bd00a202844fd806b144a2d543c689a1165626d44dd85990c2e17744e38931130220a430084bf013e1d441968b5f10120e9449e867b116a17f423884bb039501ae01589fb0086445430b809f01121802021c001005627ec07f91b921b2185c03589b5137626cc438861b0b7a25cc439898118362e7c0a88ca10e2a010c58f8acb16962be48f080bf036e3b0c2218fcd211e0eac18d807e808700ac4fd85a5054624c44a680ff0ea2024405f8405065a098443e9405159a140c0218f470855024600182a3000a0ef45908af3081616640db8ec30c4a054c0a4863d0b761054048844a8143014400f802b09be001401d8077124e01ae015806a80ef00041c690cb1cca03bc02a91e480d7185c8dc80e710c24fcc0ea90d90c02169420289b5137626cc1518981183602fc13093ee807f2d544e3897302a22d9c6b485ad0cfa00fc266806110d500d601a800080a3007c01584df00d627ec0288a2516aa1e3456b89a116562c144da89bb0bba25cc4e38981167612fc88a864516be2024104867b1e0e13843d78cf70bb215b41b880d3060e))) (q (q (ReplayFast.packedGroup 6 0xdc41a9838f089622bc4a081130c7a27644eb848b138e24c425881cb015603a40048d5f0a4d00c60158005120619ec223870d089610c44e589d106e224fc03e848b080a06840608159015605ec074402f9d861e244ec89d700fa24c414186c28023000c012802d002600041568003000a08c416e83bd09be122412b867b0222166430b80110832097439b802f0c7a18ec01882b70f16083c657842b0d2e27644a78879020100c6002802b0c2e00742cc843100f2112c477832d02d245e401989cb13a213444a788770b760414276401d800a101400e402f800a00ac30b8599087242ac4ec89d713ba1d4c3a8894f0916271c498806110ee0c6402584bf096223bc43583a50b7622d4082812900ea13b2012c005000616f4009800109be122415682570cf604443228007004a11b401087c9086e1cdc223844500de25f44eb8daf0e2615ac2ed8c5f0dc607fc296808906a900b6001800109be12241568257022203b429685d1005a00bc20c8d470efa1f243c4800301fe16f4018863d0862250c2f24031800a10e431a89d6805b000c009800109be0ab412b867b0222126439b8025800600141568645000e11b401087c9206601bc4eb401380060014015800109be122415682570cf6044416d843d004a14b437189030ba200b416e80310772004c31b902b226e2ecc4ec89dd0ea2187403e80d906e218142254013800600c4012852d0002004c12b403180060014012852d0002122401682dd0702095c08884df055a174416d843d07e216f401884190e8606344838879138e244c49689d911b2365c02685ed0bdd00c60018005005600b416e825702220ab40008489004a14b448186e305b610f41f884df0cf604f401886171f9e16c45d989d10f1218f443b82388063000c0008030805b000c00280250a5a0b6c00084df0912095c08880ff006a00bc1dc89b70027001401580030772165c15686e30cf6137c088813d0912174416d80130e2a00b42d88bb311b21e2432089cb139a27141e085650c0e252418f856f0f3e14a426884c4805b000c002802b055a1b8c33d8111027a0ee42e889030c420dc401680378c8218fc225402d8056001400182ad0dc619ec088813d120618841a989410772165c00987151e4a27644eb85b312ea01f42b28ef70c0a0c7c0168529117100d6002800309120ab429685d1087a0fc420c83330e86351c48388790f12244c4968a2d1b2d00be03f8590804b000c16d800109120ab412b867b0222009416e8035083200bc83383b8805f000c000802509120b6c00982ad04ae08c416e802f000616541b2870f006d00d6012803501e500de30983c90b621d7c1808d2c806b000c01282ad04ae000411882dd005e00c624482db0172004a017c0050056000c088848905b610f41f884df0cf6195430b85991f9e0c7c18e85b11766272c4e887890f1618f44a78877011a10c4225879f118e0cb426881df0b76032c0838fd8804b000c002802b0222000424482db087a0fc426f82ad04ae19ec01283b90b2e037c0bb860b019e15944e286410c7e24544ec9083097e0efc2cd832d0596112a012c003000a000424482db07e2137c15682570cf636840bb86550c8a007e2ca870f258a011c28d84c7085e337c304401d834217d2009c003000a044401087c922b50006001825702220ab4000801d004a14b43718013077218dc00f846d0f920b9c001852d014a017c0da8117095a106421b80391aa9007e079800d803e1654052805f180a50fc0e3800f0b0615ec0068c2300ca042a009c003000200740128111000600140158599055a095c29686e3014a0ef433d8595005e0104024803508da00843e4803108323554316897d063225cc4c58f0719fa0df426784d10a2600cc27988e1040a004a01ac02f0b2a029400f82f9021a004c33b800f09e606cc034855b2325009600180a50552046416e8a9d22fe206a00ec003000a00ac00082ad04ae19ec08882db0c2e1664012852d0dc600d41dc8637006e03cc00e81770c1608f42b289710f121e2c4b08f0719ee24e4258403990620ff200ec595180a0074a1f4037800600ac00282ad04ae1b8c2cc86170cf60444236802104be1f2433f831f063a25c44e28f0719fa014c435401d803a034c01b8bb50e0a3fe40669305019215ec51d403781a6038c2a8873a806b000c012852d0002166416d82ad04ae19ec08880310832112410480390b5500c60698086804b000c00082ad022200941dc863701c200c2012c003022200940188633178a3834663855f018900c6001859904ae19ec11e877d1789009618280910049002e0018005022211b43e48a888003000c002802b055a095c33d81110002001c23680210f9200c420c80350a5a1b8c6aa897d130225cc4c5806113b628f467e835b06fa075c268826b001604544a4843708a60ff201ac007014a024418280e70552046435681b3153a03443878e0d13120f44304862301f900c600380a501a60c9a000c003055a095c33d811105b600c420c8177089200d429686e3041200dc1dc85970c5a16ac3e4835f06de000404a403780060ab410482570dc6112401b846d0f922f4401cc35f06de039416e40378006095c37184490cf602f416e8a531216260402e877d0b2a043469f83c8806b000c08882db006210642248177055a095c33d8231006a) (ReplayFast.packedGroup 5 0x1e1c3c2864107a5004e00180050f2a11b439b84190772137c244811104ae004c1d990ab1396170c4ba88791e4e1a72009c003000a00ac39b84190772137c244861f0c42004c34e86a3046e077411f801f06a622fc00a89d913ba21e443b81b9069d005600184df0912044401380188027000c00287370772137c244811112e225e460d88770032125c2e582ed0f0e007c225400780060014000803d0b2a122423d8111000e0aec16d8bb501d644da008c003000a000437b807f0076282403982db0356029c8ad84f11775002e88a80008013000405a805f0b2a50fc9e38c6901a1000600d80030002002c1dc80090272095c008805901e500460028003005611ec30b859f09120ab42368683004214b4371801105b6052c20c83330412004c4e5897510f201f42458a650f063004363831b063213440af856f08820d3a009c003000a12241568683072218bc2018405090e15e418d831910d633f44b8897b173e1b1c2e2834e8023001401586e30c2e167c34183f1069a272c4e689c512ea01f424582a51232181c5328d0924ce0c7c121400b800a000c0048489000229fc16d83f10c9e0ab409c846d0d06008423d862f0b32271430592450045002600182ad000204e4236868308f600241dc859f277e106400a862905ba14b406d820906de1ac4001841905b605dc86a890f08e9002603880018036000c002802b02220ab412b867b0002122426f8013077a00441dc801d0b3e18dc30b800b0e2a009429686e31206174409e802f001227644eb8955138e24c48bc84bf0962106c1968057089625240bc852709ca173a004c0050056000c30b83b90c6e167c15684390b9640ac02d84310e1a24d44e589c50aca2464258841b0156149c00480e8804b001401580030002122412b84df00220ee4088801d0c6e185c00582ad0b2a004c1de867b0e1e00940998a0300520fa4201840513b2275c3a28751074a159449891f5116a12c409080ab07c204a40b780f301be11fa012c0110efa03cc002800300220ee4088801d0c6e095c30b800109be002c00980b701f62ed41b1401d8006001400883b900260ef400084df09120ab412b867b0222001c23680210f92007429686e31206174409e802500160ecc4e5807d0b823472012c0050056188400f839b11ca00dc19e401d80220074079401f800a00ac30f862106e1007600880b70c8e007a008c003000a00ac00983bd0002137c24482ad04ae19ec08885bd005a0b7401280110a5a1b8c48185d10702166430b813d005e00c42218209003a0dc41a9844b0226035c48440318056001433d86e30b32185c017813d070217444818031003a)) (q (ReplayFast.packedGroup 3 0x3540018005000202d40068009000e044426f873700160ee4087803d013d00360018009000e166400080b500be06d47b186f7287e03540078633022200343ca8ba7205e0a4c0cc877d095a029411e400d800202d402f8595036a3d8c63480d5287e1bdc0588009000e1e3c006824f093e0422005c25100010026001800b0012122400080b501aa0044088400b800a000c00480010ad24cb404f400981a6000437b809b1412005c4cb8048800f000405a80050006002c23d80ff001212240888001007a14b404f80110666001c001800500561e54236873708320ee42cb84df0912044412b801309a216cc65790ab0982) (ReplayFast.packedGroup 0 0x1000602b2000c01b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h42 h44 h56 h58 h59 h100 h106 h112 h122 h128
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3103 u108 108) u123 123) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z900,Z3913,Z900,Z900⟩,Z1494,Z2304⟩,⟨⟨(R u71 Z308 71),Z3372,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z3990,Z1041,Z1041⟩,Z1586,(R u57 Z2497 57)⟩,⟨⟨(R u44 Z531 44),Z3569,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1202,Z4074,Z1202,Z1202⟩,Z1798,(R u100 Z2685 100)⟩,⟨⟨(R u7 Z704 7),Z3789,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1392,(R u71 Z2003 71),Z2818⟩⟩,⟨⟨⟨Z35,(R Z3179 u58 58),Z35,Z35⟩,⟨Z933,Z3935,Z933,Z933⟩,Z1519,(R u42 Z2348 42)⟩,⟨⟨(R u1 Z373 1),Z3415,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z4014,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1624,(R Z2565 u58 58)⟩,⟨⟨Z580,Z3609,Z580,Z580⟩,⟨Z1237,Z4096,Z1237,Z1237⟩,Z1866,Z2710⟩,⟨⟨Z751,Z3825,Z751,Z751⟩,Z1414,(R u57 Z2078 57),Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3234 u59 59),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z3952,Z973,Z973⟩,Z1540,Z2401⟩,⟨⟨(R u42 Z434 42),Z3472,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u7 Z1116 7),Z4033,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1658 1),Z2613⟩,⟨⟨(R Z628 u69 69),Z3661,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1322,Z4135,Z1322,Z1322⟩,(R Z1902 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3866,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1431,(R u44 Z2175 44),Z2892⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,Z3974,Z999,Z999⟩,Z1566,Z2425⟩,⟨⟨Z495,Z3521,Z495,Z495⟩,⟨(R u71 Z1153 71),Z4054,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2649⟩,⟨⟨(R u70 Z668 70),Z3737,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1376,(R Z4158 u56 56),Z1376,Z1376⟩,Z1952,Z2785⟩,⟨⟨Z863,Z3888,Z863,Z863⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2233 44),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3112 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,Z3921,Z907,Z907⟩,Z1500,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3378,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z3998,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1596,(R u57 Z2505 57)⟩,⟨⟨Z548,Z3575,Z548,Z548⟩,⟨Z1212,Z4080,Z1212,Z1212⟩,(R u100 Z1831 100),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z717 71),Z3801,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1402,(R u112 (R u100 Z2042 100) 112),Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3184 u58 58),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z3939,Z942,Z942⟩,Z1525,Z2363⟩,⟨⟨(R u1 Z383 1),Z3427,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z4018,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1634,(R u122 Z2581 122)⟩,⟨⟨(R Z601 u5 5),Z3614,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1283,Z4100,Z1283,Z1283⟩,(R Z1876 u5 5),Z2721⟩,⟨⟨Z771,Z3837,Z771,Z771⟩,Z1418,(R u44 (R u42 Z2119 42) 44),Z2847⟩⟩,⟨⟨⟨Z188,(R (R (R Z3258 u123 123) u125 125) u128 128),Z188,Z188⟩,⟨Z978,Z3960,Z978,Z978⟩,Z1547,(R u112 Z2411 112)⟩,⟨⟨Z448,Z3493,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4039,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1673 65),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z641 6),Z3670,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1344 u59 59),Z4139,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1924 6),Z2759⟩,⟨⟨(R u1 Z811 1),Z3875,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1442,Z2183,Z2901⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3323,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z3978,Z1003,Z1003⟩,Z1571,(R u112 Z2465 112)⟩,⟨⟨Z504,Z3545,Z504,Z504⟩,⟨Z1163,(R Z4059 u56 56),Z1163,Z1163⟩,(R Z1768 u36 36),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨(R u70 Z676 70),Z3752,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1380,(R Z4162 u56 56),Z1380,Z1380⟩,(R u7 Z1974 7),Z2790⟩,⟨⟨Z873,Z3901,Z873,Z873⟩,Z1481,Z2278,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3122 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z3927,Z919,Z919⟩,Z1509,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3385,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1060 6),Z4004,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1610,Z2547⟩,⟨⟨Z567,Z3589,Z567,Z567⟩,⟨(R u57 Z1223 57),Z4085,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R u100 Z1846 100) u108 108),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z726 71),Z3808,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1406,(R u100 Z2049 100),Z2834⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3204,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z3944,Z951,Z951⟩,Z1531,(R Z2380 u106 106)⟩,⟨⟨(R u65 Z396 65),Z3443,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z4025,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1638 u128 128),(R u122 Z2585 122)⟩,⟨⟨Z612,Z3620,Z612,Z612⟩,⟨(R Z1294 u58 58),Z4126,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1884,Z2725⟩,⟨⟨(R u112 Z778 112),Z3854,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1422,(R u42 Z2126 42),Z2854⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3262 u123 123) u128 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z985,Z3966,Z985,Z985⟩,Z1553,(R u112 Z2415 112)⟩,⟨⟨(R Z472 u106 106),Z3505,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1130 7),(R Z4044 u56 56),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u42 Z1701 42),Z2639⟩,⟨⟨(R u6 Z648 6),Z3713,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1348 u59 59),Z4150,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1940 70),Z2770⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3879,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1453,Z2214,Z2908⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3333,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1022,Z3982,Z1022,Z1022⟩,Z1576,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z512,Z3553,Z512,Z512⟩,⟨(R Z1187 u56 56),Z4063,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u100 Z1775 100),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z688 7),Z3775,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1384,Z4166,Z1384,Z1384⟩,(R u71 Z1988 71),Z2794⟩,⟨⟨Z882,Z3905,Z882,Z882⟩,Z1485,Z2287,(R u122 (R u121 Z2981 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3160,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R Z3931 u56 56),Z926,Z926⟩,Z1513,(R u42 Z2336 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3408,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z4009,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1616,Z2554⟩,⟨⟨(R Z576 u108 108),Z3596,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1231 57),Z4089,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R u100 Z1850 100) u108 108),Z2703⟩,⟨⟨(R u71 Z732 71),Z3817,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,(R u57 (R u42 Z2070 42) 57),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3221,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z957,Z3948,Z957,Z957⟩,Z1535,Z2395⟩,⟨⟨Z421,Z3458,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4029,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1647 1),Z2595⟩,⟨⟨Z619,Z3633,Z619,Z619⟩,⟨Z1312,Z4130,Z1312,Z1312⟩,Z1892,Z2742⟩,⟨⟨Z792,Z3861,Z792,Z792⟩,Z1426,(R u42 Z2135 42),Z2858⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3271,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z3970,Z992,Z992⟩,Z1562,Z2420⟩,⟨⟨Z481,Z3512,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4048,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1722 100),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z656,Z3722,Z656,Z656⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4154 u56 56),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1947 70),Z2780⟩,⟨⟨Z854,Z3883,Z854,Z854⟩,Z1462,(R (R Z2221 u108 108) u123 123),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3341,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z3986,Z1034,Z1034⟩,Z1582,(R (R u112 (R Z2487 u108 108) 112) u128 128)⟩,⟨⟨Z521,Z3563,Z521,Z521⟩,⟨Z1194,Z4070,Z1194,Z1194⟩,Z1783,Z2680⟩,⟨⟨(R u7 Z697 7),Z3783,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1388,(R u71 Z1997 71),Z2804⟩,⟨⟨Z895,Z3909,Z895,Z895⟩,Z1490,Z2299,(R u44 Z3071 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3106 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z902,Z3914,Z902,Z902⟩,Z1496,Z2306⟩,⟨⟨(R u71 Z309 71),Z3373,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,Z3995,Z1043,Z1043⟩,Z1587,(R u57 Z2499 57)⟩,⟨⟨(R u44 Z534 44),Z3570,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1204,Z4075,Z1204,Z1204⟩,(R u100 Z1826 100),Z2686⟩,⟨⟨(R u7 Z706 7),Z3792,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1393,(R u71 Z2004 71),Z2819⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3180 u58 58),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3936,Z935,Z935⟩,Z1520,(R u112 Z2357 112)⟩,⟨⟨(R u1 Z376 1),Z3422,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z4015,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1625,(R Z2566 u58 58)⟩,⟨⟨Z590,Z3610,Z590,Z590⟩,⟨Z1269,Z4097,Z1269,Z1269⟩,Z1869,Z2712⟩,⟨⟨(R Z761 u48 48),Z3830,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1415,(R u57 Z2080 57),Z2844⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3236 u59 59),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z975,Z3953,Z975,Z975⟩,Z1541,(R Z2404 u48 48)⟩,⟨⟨(R u42 Z437 42),Z3488,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1659 1),(R Z2615 u59 59)⟩,⟨⟨Z633,Z3663,Z633,Z633⟩,⟨Z1327,(R Z4136 u56 56),Z1327,Z1327⟩,(R u6 Z1912 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3868,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1433,(R u44 Z2177 44),Z2895⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3319,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3975,Z1000,Z1000⟩,Z1567,Z2427⟩,⟨⟨Z496,Z3522,Z496,Z496⟩,⟨(R u71 Z1155 71),Z4056,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1758,Z2651⟩,⟨⟨(R u70 Z670 70),Z3738,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1377,Z4159,Z1377,Z1377⟩,Z1958,Z2786⟩,⟨⟨Z866,Z3897,Z866,Z866⟩,(R Z1478 u125 125),(R u44 (R u42 Z2239 42) 44),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3116 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z909,Z3922,Z909,Z909⟩,Z1502,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z313 71),Z3380,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1601,(R u57 Z2506 57)⟩,⟨⟨Z554,Z3577,Z554,Z554⟩,⟨Z1213,Z4081,Z1213,Z1213⟩,(R u100 Z1832 100),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z720 71),Z3803,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1403,(R u100 Z2043 100),Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 Z3201 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z3941,Z945,Z945⟩,Z1528,Z2365⟩,⟨⟨(R u1 Z385 1),Z3432,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),Z4019,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1635 u128 128),(R u122 Z2582 122)⟩,⟨⟨(R Z602 u5 5),Z3615,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z4101,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1880,Z2722⟩,⟨⟨(R u112 Z772 112),Z3839,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1419,(R u44 (R u42 Z2121 42) 44),Z2849⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z3961,Z979,Z979⟩,Z1549,(R u112 Z2412 112)⟩,⟨⟨Z450,Z3498,Z450,Z450⟩,⟨(R u7 Z1126 7),Z4041,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1679 65),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3707,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1345 u59 59),Z4147,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1925 6),Z2760⟩,⟨⟨(R u65 Z821 65),Z3876,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1450,Z2185,Z2904⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3327,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3979,Z1004,Z1004⟩,Z1572,(R u112 Z2470 112)⟩,⟨⟨Z506,Z3546,Z506,Z506⟩,⟨Z1168,Z4060,Z1168,Z1168⟩,(R Z1769 u36 36),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u70 Z677 70),Z3756,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1381,(R Z4163 u56 56),Z1381,Z1381⟩,(R u7 Z1976 7),Z2791⟩,⟨⟨Z875,Z3902,Z875,Z875⟩,Z1482,Z2280,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3123 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z3928,Z921,Z921⟩,Z1510,Z2329⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3386,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),Z4005,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1612,Z2548⟩,⟨⟨Z570,Z3591,Z570,Z570⟩,⟨(R u57 Z1225 57),(R Z4086 u56 56),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R u100 Z1847 100) u108 108),Z2695⟩,⟨⟨(R u71 Z727 71),Z3810,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1407,(R u112 Z2051 112),Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3208 u125 125) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z3945,Z952,Z952⟩,Z1532,Z2382⟩,⟨⟨(R u65 Z399 65),Z3445,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z4026,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1639 u128 128),Z2586⟩,⟨⟨Z613,Z3623,Z613,Z613⟩,⟨(R Z1295 u58 58),Z4127,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1886,Z2726⟩,⟨⟨(R u112 Z781 112),Z3858,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1423,(R u44 (R u42 Z2128 42) 44),Z2855⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3263 u123 123) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z3967,Z987,Z987⟩,Z1555,(R u112 Z2416 112)⟩,⟨⟨Z474,Z3508,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4045,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u42 Z1710 42),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3718,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1365,Z4151,Z1365,Z1365⟩,(R u70 Z1941 70),Z2771⟩,⟨⟨Z845,Z3880,Z845,Z845⟩,Z1454,(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3335,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1025 u5 5),Z3983,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1578,(R (R u112 (R Z2484 u108 108) 112) u128 128)⟩,⟨⟨Z513,Z3555,Z513,Z513⟩,⟨Z1190,Z4064,Z1190,Z1190⟩,(R u100 Z1777 100),Z2677⟩,⟨⟨(R u7 Z691 7),Z3776,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1385,Z4167,Z1385,Z1385⟩,(R u71 Z1991 71),Z2800⟩,⟨⟨Z884,Z3906,Z884,Z884⟩,Z1486,Z2289,(R u122 (R Z2998 u106 106) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3172,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,(R Z3932 u56 56),Z928,Z928⟩,Z1516,Z2337⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3410,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z4010,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1618,Z2560⟩,⟨⟨(R Z577 u108 108),Z3598,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1232 57),Z4092,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R u100 Z1851 100) u108 108),Z2704⟩,⟨⟨Z735,Z3820,Z735,Z735⟩,Z1411,(R u57 (R u42 Z2072 42) 57),Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z3949,Z958,Z958⟩,Z1537,Z2396⟩,⟨⟨Z424,Z3467,Z424,Z424⟩,⟨Z1105,Z4030,Z1105,Z1105⟩,(R u1 Z1653 1),Z2598⟩,⟨⟨Z622,Z3641,Z622,Z622⟩,⟨(R u122 Z1313 122),Z4131,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1895,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3862,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1427,(R (R u42 Z2142 42) u58 58),Z2886⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3277,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z994,(R Z3971 u56 56),Z994,Z994⟩,Z1563,Z2421⟩,⟨⟨Z484,Z3515,Z484,Z484⟩,⟨(R u71 Z1148 71),Z4049,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1725,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z661 70),Z3727,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1373 u123 123),Z4155,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1949 70),Z2781⟩,⟨⟨Z856,Z3884,Z856,Z856⟩,Z1468,(R (R Z2222 u105 105) u123 123),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3351,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z3987,Z1035,Z1035⟩,Z1583,(R u57 Z2490 57)⟩,⟨⟨Z522,Z3564,Z522,Z522⟩,⟨Z1196,Z4071,Z1196,Z1196⟩,Z1784,(R u100 Z2681 100)⟩,⟨⟨(R u7 Z700 7),Z3784,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1389,(R u71 Z1999 71),Z2805⟩,⟨⟨Z896,Z3910,Z896,Z896⟩,Z1491,Z2300,(R u44 Z3072 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3110 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z903,Z3919,Z903,Z903⟩,Z1497,Z2311⟩,⟨⟨(R u71 Z310 71),Z3375,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z3996,Z1045,Z1045⟩,Z1589,(R u57 Z2502 57)⟩,⟨⟨(R u44 Z540 44),Z3572,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1207,Z4076,Z1207,Z1207⟩,(R u100 Z1828 100),(R u100 Z2687 100)⟩,⟨⟨Z709,Z3795,Z709,Z709⟩,Z1394,Z2005,Z2820⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3181 u58 58),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3937,Z937,Z937⟩,Z1522,(R u112 Z2358 112)⟩,⟨⟨(R u1 Z379 1),Z3424,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1079,Z4016,Z1079,Z1079⟩,Z1627,(R Z2567 u58 58)⟩,⟨⟨Z596,Z3611,Z596,Z596⟩,⟨Z1275,(R Z4098 u56 56),Z1275,Z1275⟩,(R Z1874 u5 5),Z2713⟩,⟨⟨(R Z763 u48 48),Z3833,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1416,(R u57 Z2081 57),Z2845⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3237 u59 59),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z976,Z3954,Z976,Z976⟩,Z1543,(R u112 Z2409 112)⟩,⟨⟨(R u42 Z440 42),Z3489,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u7 Z1120 7),Z4035,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1661,(R Z2616 u59 59)⟩,⟨⟨(R u6 Z635 6),Z3665,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1334,Z4137,Z1334,Z1334⟩,(R u6 Z1915 6),Z2753⟩,⟨⟨(R u1 Z806 1),Z3873,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1439,(R u44 Z2179 44),Z2897⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3320,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z3976,Z1001,Z1001⟩,Z1569,Z2434⟩,⟨⟨Z501,Z3524,Z501,Z501⟩,⟨(R u71 Z1156 71),Z4057,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,Z2656⟩,⟨⟨(R u70 Z673 70),Z3739,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1378,Z4160,Z1378,Z1378⟩,(R u7 Z1971 7),Z2787⟩,⟨⟨Z868,Z3898,Z868,Z868⟩,(R (R Z1479 u89 89) u125 125),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3117 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z3925,Z913,Z913⟩,Z1505,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3382,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),Z4002,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1608,Z2541⟩,⟨⟨Z559,Z3578,Z559,Z559⟩,⟨Z1214,Z4083,Z1214,Z1214⟩,(R u100 Z1837 100),Z2691⟩,⟨⟨(R u71 Z721 71),Z3805,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1404,(R u112 Z2045 112),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3202 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z3942,Z947,Z947⟩,Z1529,(R u112 Z2369 112)⟩,⟨⟨(R u1 Z386 1),Z3437,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z4022,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1636 u128 128),Z2583⟩,⟨⟨Z609,Z3616,Z609,Z609⟩,⟨(R Z1292 u58 58),Z4123,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1881,Z2723⟩,⟨⟨(R u112 Z775 112),Z3840,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1420,(R u42 Z2122 42),Z2850⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z982,Z3962,Z982,Z982⟩,Z1550,(R u112 Z2413 112)⟩,⟨⟨Z459,Z3500,Z459,Z459⟩,⟨(R u7 Z1127 7),Z4042,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1687 u105 105) u113 113),Z2627⟩,⟨⟨(R u6 Z644 6),Z3708,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1346 u59 59),Z4148,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1935 70),Z2761⟩,⟨⟨(R u65 Z824 65),Z3877,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1451,Z2188,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3328,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z3980,Z1013,Z1013⟩,Z1573,(R u112 Z2476 112)⟩,⟨⟨Z507,Z3548,Z507,Z507⟩,⟨Z1174,Z4061,Z1174,Z1174⟩,(R u100 Z1773 100),Z2674⟩,⟨⟨(R u70 Z679 70),Z3757,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1382,(R Z4164 u56 56),Z1382,Z1382⟩,(R u7 Z1977 7),Z2792⟩,⟨⟨Z876,Z3903,Z876,Z876⟩,Z1483,Z2283,(R u122 (R u121 Z2977 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3124 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z3929,Z924,Z924⟩,Z1511,(R u42 Z2334 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3388,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1065 6),(R Z4007 u56 56),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1613,Z2551⟩,⟨⟨Z574,Z3593,Z574,Z574⟩,⟨(R u57 Z1226 57),Z4087,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1848 100),Z2700⟩,⟨⟨(R u71 Z729 71),Z3811,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1408,(R u112 (R u100 Z2054 100) 112),Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3211,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z953,Z3946,Z953,Z953⟩,Z1533,Z2393⟩,⟨⟨(R u65 Z405 65),Z3446,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4027,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1640,(R Z2590 u113 113)⟩,⟨⟨Z616,Z3625,Z616,Z616⟩,⟨(R u122 Z1308 122),(R Z4128 u56 56),(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1889,Z2729⟩,⟨⟨(R u112 Z784 112),Z3859,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1424,(R u44 (R u42 Z2130 42) 44),Z2856⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3265,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,Z3968,Z990,Z990⟩,Z1558,(R u112 Z2418 112)⟩,⟨⟨Z477,Z3509,Z477,Z477⟩,⟨(R u71 Z1142 71),Z4046,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1716 u36 36),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3719,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4152,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1944 70),(R Z2776 u56 56)⟩,⟨⟨Z847,Z3881,Z847,Z847⟩,Z1456,(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3337,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z3984,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1579,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z516,Z3557,Z516,Z516⟩,⟨Z1191,Z4067,Z1191,Z1191⟩,(R u100 Z1778 100),Z2678⟩,⟨⟨(R u7 Z694 7),Z3778,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1386,(R u71 Z1993 71),Z2801⟩,⟨⟨Z892,Z3907,Z892,Z892⟩,Z1487,Z2291,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3173,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3933,Z929,Z929⟩,Z1517,Z2339⟩,⟨⟨Z368,Z3412,Z368,Z368⟩,⟨(R u6 Z1073 6),Z4011,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1619,(R Z2562 u58 58)⟩,⟨⟨(R Z578 u108 108),Z3602,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1234 57),Z4093,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,Z2706⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,Z1412,(R u57 (R u42 Z2074 42) 57),Z2840⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3232 u59 59),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z960,Z3950,Z960,Z960⟩,Z1538,Z2398⟩,⟨⟨(R u42 Z431 42),Z3469,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1110,Z4031,Z1110,Z1110⟩,(R u1 Z1655 1),Z2601⟩,⟨⟨Z625,Z3644,Z625,Z625⟩,⟨(R u122 Z1315 122),Z4133,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R Z1900 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3863,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1428,Z2170,Z2888⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3290 u48 48) u56 56),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z995,(R Z3972 u56 56),Z995,Z995⟩,Z1564,Z2422⟩,⟨⟨Z490,Z3517,Z490,Z490⟩,⟨(R u71 Z1150 71),Z4050,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1731 100),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3733,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4156,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1950 70),Z2782⟩,⟨⟨Z858,Z3886,Z858,Z858⟩,(R Z1475 u89 89),(R u44 (R u42 Z2226 42) 44),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3352,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z3988,Z1037,Z1037⟩,Z1584,(R u57 Z2493 57)⟩,⟨⟨Z526,Z3566,Z526,Z526⟩,⟨Z1198,Z4072,Z1198,Z1198⟩,Z1786,Z2682⟩,⟨⟨(R u7 Z701 7),Z3786,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1390,(R u71 Z2000 71),Z2806⟩,⟨⟨Z897,Z3911,Z897,Z897⟩,Z1492,Z2301,(R (R Z3074 u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3111 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z3920,Z905,Z905⟩,Z1499,Z2317⟩,⟨⟨(R u71 Z311 71),Z3376,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z3997,Z1048,Z1048⟩,Z1591,(R u57 Z2503 57)⟩,⟨⟨(R u44 Z543 44),Z3574,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1210,Z4077,Z1210,Z1210⟩,(R u100 Z1829 100),Z2688⟩,⟨⟨(R u71 Z714 71),Z3799,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,(R u100 Z2038 100),Z2821⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3183 u58 58),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3938,Z939,Z939⟩,Z1523,(R u112 Z2359 112)⟩,⟨⟨(R u1 Z382 1),Z3425,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z4017,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1630,(R u122 Z2578 122)⟩,⟨⟨Z599,Z3613,Z599,Z599⟩,⟨Z1277,Z4099,Z1277,Z1277⟩,(R Z1875 u5 5),Z2716⟩,⟨⟨(R u112 Z769 112),Z3835,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1417,(R u57 Z2083 57),Z2846⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3257,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z977,Z3959,Z977,Z977⟩,Z1544,(R u112 Z2410 112)⟩,⟨⟨Z442,Z3491,Z442,Z442⟩,⟨(R u7 Z1122 7),Z4038,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1670 65),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z638 6),Z3668,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1336,Z4138,Z1336,Z1336⟩,(R u6 Z1923 6),Z2758⟩,⟨⟨(R u1 Z809 1),Z3874,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1440,Z2181,Z2898⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3321,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3977,Z1002,Z1002⟩,Z1570,(R u112 Z2463 112)⟩,⟨⟨Z503,Z3531,Z503,Z503⟩,⟨Z1158,Z4058,Z1158,Z1158⟩,Z1763,Z2662⟩,⟨⟨(R u70 Z674 70),Z3741,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1379,Z4161,Z1379,Z1379⟩,(R u7 Z1973 7),Z2788⟩,⟨⟨Z872,Z3899,Z872,Z872⟩,(R (R Z1480 u89 89) u125 125),Z2276,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3118 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z3926,Z916,Z916⟩,Z1508,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3384,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z4003,Z1057,Z1057⟩,Z1609,Z2542⟩,⟨⟨Z561,Z3579,Z561,Z561⟩,⟨(R u57 Z1220 57),Z4084,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1841 100),(R u100 Z2692 100)⟩,⟨⟨(R u71 Z723 71),Z3806,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1405,(R u112 (R u100 Z2048 100) 112),Z2833⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3203 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,Z3943,Z950,Z950⟩,Z1530,(R u112 Z2371 112)⟩,⟨⟨Z391,Z3441,Z391,Z391⟩,⟨(R u70 Z1095 70),Z4023,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1637 u128 128),(R u122 Z2584 122)⟩,⟨⟨Z610,Z3619,Z610,Z610⟩,⟨(R Z1293 u58 58),Z4125,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1883,Z2724⟩,⟨⟨Z777,Z3841,Z777,Z777⟩,Z1421,(R u42 Z2124 42),Z2853⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3261 u125 125) u128 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z983,Z3965,Z983,Z983⟩,Z1552,(R u112 Z2414 112)⟩,⟨⟨(R Z469 u106 106),Z3501,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1129 7),Z4043,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1693,Z2630⟩,⟨⟨(R u6 Z647 6),Z3710,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1347 u59 59),(R Z4149 u56 56),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1938 70),Z2762⟩,⟨⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1452,(R Z2196 u59 59),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3331,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z3981,Z1019,Z1019⟩,Z1575,(R (R u112 (R Z2482 u108 108) 112) u128 128)⟩,⟨⟨Z510,Z3550,Z510,Z510⟩,⟨(R Z1186 u56 56),Z4062,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u100 Z1774 100),Z2675⟩,⟨⟨Z686,Z3763,Z686,Z686⟩,⟨Z1383,Z4165,Z1383,Z1383⟩,(R u7 Z1978 7),Z2793⟩,⟨⟨Z878,Z3904,Z878,Z878⟩,Z1484,Z2285,(R u122 (R u121 Z2979 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z3930,Z925,Z925⟩,Z1512,(R u42 Z2335 42)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3390,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4008 u56 56),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1615,Z2553⟩,⟨⟨(R Z575 u108 108),Z3595,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1229 57),Z4088,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R u100 Z1849 100) u108 108),Z2701⟩,⟨⟨(R u71 Z730 71),Z3816,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R u57 (R u42 Z2067 42) 57),Z2837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3220,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z955,Z3947,Z955,Z955⟩,Z1534,Z2394⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3456,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1102 70),(R Z4028 u56 56),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1644 1),Z2594⟩,⟨⟨Z618,Z3627,Z618,Z618⟩,⟨(R u122 Z1310 122),Z4129,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1890,Z2736⟩,⟨⟨Z786,Z3860,Z786,Z786⟩,Z1425,(R u44 (R u42 Z2132 42) 44),Z2857⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3268,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z991,Z3969,Z991,Z991⟩,Z1561,Z2419⟩,⟨⟨Z480,Z3510,Z480,Z480⟩,⟨(R u71 Z1144 71),Z4047,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1720 100),(R Z2643 u113 113)⟩,⟨⟨(R u6 Z653 6),Z3721,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4153,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1946 70),(R Z2777 u56 56)⟩,⟨⟨Z849,Z3882,Z849,Z849⟩,Z1457,(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3339,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z3985,Z1032,Z1032⟩,Z1581,(R (R u112 (R Z2486 u108 108) 112) u128 128)⟩,⟨⟨Z519,Z3559,Z519,Z519⟩,⟨Z1193,Z4068,Z1193,Z1193⟩,(R u100 Z1780 100),(R u100 Z2679 100)⟩,⟨⟨(R u7 Z695 7),Z3780,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1387,(R u71 Z1994 71),Z2802⟩,⟨⟨Z894,Z3908,Z894,Z894⟩,Z1488,Z2297,(R u44 Z3069 44)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3178,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z3934,Z931,Z931⟩,Z1518,(R u42 Z2346 42)⟩,⟨⟨(R u1 Z370 1),Z3413,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z4013,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1621,(R Z2563 u58 58)⟩,⟨⟨(R Z579 u108 108),Z3606,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1235 57),Z4095,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1860,Z2707⟩,⟨⟨Z745,Z3824,Z745,Z745⟩,Z1413,(R u57 Z2076 57),Z2841⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3233 u59 59),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z964,Z3951,Z964,Z964⟩,Z1539,Z2399⟩,⟨⟨Z433,Z3470,Z433,Z433⟩,⟨(R u7 Z1113 7),Z4032,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1656 1),Z2607⟩,⟨⟨(R Z627 u69 69),Z3645,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1316 u89 89),Z4134,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R Z1901 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z800 1),Z3864,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1429,(R u44 Z2174 44),Z2889⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z3973,Z998,Z998⟩,Z1565,Z2424⟩,⟨⟨Z493,Z3519,Z493,Z493⟩,⟨(R u71 Z1152 71),Z4053,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1744 u106 106),Z2647⟩,⟨⟨(R u70 Z667 70),Z3735,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,Z4157,Z1375,Z1375⟩,(R u70 Z1951 70),Z2783⟩,⟨⟨Z860,Z3887,Z860,Z860⟩,(R (R Z1476 u89 89) u125 125),(R u44 (R u42 Z2227 42) 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3353,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,Z3989,Z1039,Z1039⟩,Z1585,(R u57 Z2496 57)⟩,⟨⟨Z527,Z3568,Z527,Z527⟩,⟨Z1200,(R Z4073 u56 56),Z1200,Z1200⟩,Z1789,(R u100 Z2683 100)⟩,⟨⟨(R u7 Z703 7),Z3787,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1391,(R u71 Z2002 71),Z2817⟩,⟨⟨Z898,Z3912,Z898,Z898⟩,Z1493,Z2302,(R u122 Z3093 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
