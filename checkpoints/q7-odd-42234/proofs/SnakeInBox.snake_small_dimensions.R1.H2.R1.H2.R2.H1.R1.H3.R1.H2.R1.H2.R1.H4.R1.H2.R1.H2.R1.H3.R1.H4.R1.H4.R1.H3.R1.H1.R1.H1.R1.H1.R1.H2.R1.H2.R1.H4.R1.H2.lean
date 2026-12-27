import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2466175 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057856689) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 105563317338136) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 1744981)) (node (node (lf 647215) (lf 3178765) (lf 647215) (lf 647215)) (node (lf 97318121808009) (lf 13422755912) (lf 97318121808009) (lf 97318121808009)) (lf 292766964886405152) (lf 53332690034719)) (node (node (lf 47830836387863) (lf 3244363) (lf 47830836387863) (lf 47830836387863)) (lf 4228243499) (lf 47834058006599) (lf 7449894951)) (node (node (lf 2214830107) (lf 1187847) (lf 2214830107) (lf 2214830107)) (lf 101167217803412) (lf 13758980293) (lf 62129722662989))) (node (node (node (lf 172037) (lf 1024108) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 11274993704) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187757) (lf 51682885648454)) (node (node (lf 663569) (lf 3326229) (lf 663569) (lf 663569)) (node (lf 58827831877675) (lf 16912449622) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545776) (lf 6510329936)) (node (node (lf 252219172996694036) (lf 3342701) (lf 252219172996694036) (lf 252219172996694036)) (lf 35737416622125) (lf 468414498119122952) (lf 7584161833)) (node (node (lf 2214846491) (lf 1106006) (lf 2214846491) (lf 2214846491)) (lf 4362543145) (lf 7449731147) (lf 139104127639757))) (node (node (node (lf 1122313) (lf 1958111) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 128654940913716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401697964) (lf 51683154018330)) (node (node (lf 10403094675) (lf 3227941) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 131957099724906) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 141302345441441)) (node (node (lf 119309428072601) (lf 1187973) (lf 119309428072601) (lf 119309428072601)) (lf 132504104607919) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 14966579351) (lf 10201735192) (lf 14966579351) (lf 14966579351)) (lf 106115288703145) (lf 53331750412365) (lf 7584211051))) (node (node (node (lf 9887797121271134814212) (lf 3162371) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 95668720124038) (lf 116561118134336) (lf 95668720124038) (lf 95668720124038)) (lf 12953575611) (lf 15101239501)) (node (node (lf 86321931657363) (lf 3211583) (lf 86321931657363) (lf 86321931657363)) (lf 11611234469) (lf 117111478853827) (lf 486445941139456068)) (node (node (lf 10404368998033204142098) (lf 1089622) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959840803) (lf 129207314784459) (lf 130857723322570)) (node (node (lf 123705863954585) (lf 14630920282) (lf 123705863954585) (lf 123705863954585)) (lf 279256166205571098) (lf 132505178579145) (lf 1974385)))) (node (node (node (node (lf 1204357) (lf 132506789224625) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 119856968712216) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 46734747664404)) (node (node (lf 1695889) (lf 3293453) (lf 1695889) (lf 1695889)) (node (lf 101716705222793) (lf 123159530176596) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389105) (lf 52232909938719)) (node (node (lf 5838659603) (lf 3178833) (lf 5838659603) (lf 5838659603)) (lf 11879702699) (lf 5839052867) (lf 60480119652390)) (node (node (lf 4093911069) (lf 11275395112) (lf 4093911069) (lf 4093911069)) (lf 3422871575) (lf 1712333) (lf 68726792429645))) (node (node (node (lf 1220741) (lf 8389492796) (lf 1220741) (lf 1220741)) (node (lf 88255274414894044227608580) (lf 128654135607336) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 103916399665309) (lf 123709622493385)) (node (node (lf 1712273) (lf 3277079) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 131956025983066) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602263833815416992) (lf 6510215200)) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (lf 35737416605737) (lf 110514274869385) (lf 66528037642341)) (node (node (lf 2080595991) (lf 15033491552) (lf 2080595991) (lf 2080595991)) (lf 8120639529) (lf 14027448523) (lf 132507057823917))) (node (node (node (lf 79791760605864921497911300) (lf 140753462083774) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751782947) (lf 105565599039546) (lf 2751782947) (lf 2751782947)) (lf 9298023808193998979228) (lf 14967070875)) (node (node (lf 29138736029715) (lf 3195179) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 138554572243056) (lf 1417261) (lf 1417261)) (lf 55530236715075) (lf 6778806339)) (node (node (lf 7969822190145161576596) (lf 11275378728) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132504104607913) (lf 8560262142083443753096) (lf 128108407095464)) (node (node (lf 35736342749213) (lf 12080783412) (lf 35736342749213) (lf 35736342749213)) (lf 105565532881064) (lf 53331750395977) (lf 7584210991))) (node (node (node (lf 1286277) (lf 3227907) (lf 1286277) (lf 1286277)) (node (lf 26940786663433) (lf 125357211287616) (lf 26940786663433) (lf 26940786663433)) (lf 12819325087) (lf 16980385949)) (node (node (lf 117110136283283) (lf 3178821) (lf 117110136283283) (lf 117110136283283)) (lf 12685025453) (lf 125908377182403) (lf 486445941139210276)) (node (node (lf 102814874558611) (lf 15033475168) (lf 102814874558611) (lf 102814874558611)) (lf 33538661834773) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 123708011454621) (lf 15302008932) (lf 123708011454621) (lf 123708011454621)) (lf 103916399583387) (lf 8855446076609906966672) (lf 62129856716849)))) (node (node (node (node (lf 1335431) (lf 9445818464107209818288) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 131951596797976) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311917) (lf 14564368533)) (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 14228062292) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 15101321435)) (node (node (lf 83573018345606) (lf 3342673) (lf 83573018345606) (lf 83573018345606)) (lf 11745452199) (lf 109964519030918) (lf 60479716769830)) (node (node (lf 12684861595) (lf 12483354682) (lf 12684861595) (lf 12684861595)) (lf 30789681332246) (lf 1941709) (lf 110016824868412175078228012))) (node (node (node (lf 73735) (lf 16980484285) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138605) (lf 123159866671304)) (node (node (lf 3422724115) (lf 3277083) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 128657893703776) (lf 129204361732267) (lf 129204361732267)) (lf 5570601027) (lf 15101321377)) (node (node (lf 119309428007063) (lf 3187075) (lf 119309428007063) (lf 119309428007063)) (lf 91880723694654925561987088) (lf 119310502125705) (lf 66527500738601)) (node (node (lf 6375858207) (lf 15704580202) (lf 6375858207) (lf 6375858207)) (lf 66524816023605) (lf 13893198023) (lf 139104127590573))) (node (node (node (lf 7379454313395251101828) (lf 17248952545) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 335911) (lf 119859250413626) (lf 335911) (lf 335911)) (lf 35738356244511) (lf 15101288653)) (node (node (lf 46732801122323) (lf 3178801) (lf 46732801122323) (lf 46732801122323)) (lf 3288703013) (lf 46734412161093) (lf 811043)) (node (node (lf 1269787) (lf 12483338298) (lf 1269787) (lf 1269787)) (lf 8855301943827497287824) (lf 58829979639883) (lf 61030211084331)) (node (node (lf 35736342732825) (lf 12886089792) (lf 35736342732825) (lf 35736342732825)) (lf 1531963) (lf 101553310987325458780586000) (lf 16175194347))) (node (node (node (lf 1679517) (lf 3318163) (lf 1679517) (lf 1679517)) (node (lf 3837174991453258285064) (lf 138551351017536) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738356260897) (lf 1008926177527169180)) (node (node (lf 117110136348821) (lf 3342661) (lf 117110136348821) (lf 117110136348821)) (lf 15906349229) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 120407194820755) (lf 15704563818) (lf 120407194820755) (lf 120407194820755)) (lf 270246767524986916) (lf 1679437) (lf 62129722712141)) (node (node (lf 8265006124671624773776) (lf 16107315312) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 855787295844155546) (lf 5704933443) (lf 508967238012370992)))) (node (node (node (node (lf 1597603) (lf 811059) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 102265856147496) (lf 55528894275619) (lf 55528894275619)) (lf 95507501207548606221221916) (lf 52232641470535)) (node (node (lf 1187857) (lf 3178773) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 15301640278) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 14967070879)) (node (node (lf 18143619768341) (lf 3318163) (lf 18143619768341) (lf 18143619768341)) (lf 16040452263) (lf 44535120453701) (lf 7047258185)) (node (node (lf 12684861589) (lf 13422878792) (lf 12684861589) (lf 12684861589)) (lf 4362543157) (lf 6376005711) (lf 132507057873069))) (node (node (node (lf 1122439) (lf 2105535) (lf 1122439) (lf 1122439)) (node (lf 125905692598437) (lf 12080300084) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472861) (lf 1794139)) (node (node (lf 5570224147) (lf 3277089) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 128658162139236) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 17248821465)) (node (node (lf 101715094446217) (lf 1106053) (lf 101715094446217) (lf 101715094446217)) (lf 106114751783085) (lf 128106595131529) (lf 62129453998121)) (node (node (lf 14966595743) (lf 1106040) (lf 14966595743) (lf 14966595743)) (lf 35737953443865) (lf 16040714439) (lf 9298240007368015970476))) (node (node (node (lf 368645) (lf 141304224686273) (lf 368645) (lf 368645)) (node (lf 385063) (lf 131953878499386) (lf 385063) (lf 385063)) (lf 4228341791) (lf 16980336853)) (node (node (lf 46732801187861) (lf 3309873) (lf 46732801187861) (lf 46732801187861)) (lf 7315234853) (lf 97926090784102505085681668) (lf 59930162520133)) (node (node (lf 50029859659795) (lf 13422862408) (lf 50029859659795) (lf 50029859659795)) (lf 3557187603) (lf 12175328519692063703115) (lf 495455339819909162)) (node (node (lf 87045020344130017658339344) (lf 14228267092) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064487963) (lf 123709085573321) (lf 16175194287))) (node (node (node (lf 385041) (lf 3211529) (lf 385041) (lf 385041)) (node (lf 101716168335497) (lf 123158724870216) (lf 101716168335497) (lf 101716168335497)) (lf 292768064666533936) (lf 1135030265628426396)) (node (node (lf 7822230220957885309060) (lf 3293511) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3288719399) (lf 8412670172896167501956) (lf 127558718357668)) (node (node (lf 981871590655615122) (lf 1089656) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916265447589) (lf 5436448837) (lf 59930565189677)) (node (node (lf 2885984291) (lf 16912621692) (lf 2885984291) (lf 2885984291)) (lf 35738222026805) (lf 5839151123) (lf 141303419363561))))) (node (node (node (node (node (lf 286739) (lf 132507057660081) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 109961363914776) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 46734814781461)) (node (node (lf 9961593105864873607174) (lf 3195149) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289445) (lf 138551887888456) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421881) (lf 53332690001999)) (node (node (lf 5838675991) (lf 3260747) (lf 5838675991) (lf 5838675991)) (lf 4228243495) (lf 5302198343) (lf 6644359207)) (node (node (lf 1946378261) (lf 1105937) (lf 1946378261) (lf 1946378261)) (lf 103366241058964) (lf 1679563) (lf 62129722662957))) (node (node (node (lf 303109) (lf 8389492796) (lf 303109) (lf 303109)) (node (lf 88253503491431971867082756) (lf 119858042454056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187741) (lf 51682885648406)) (node (node (lf 1187977) (lf 3162391) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 123159932829786) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545760) (lf 6510329888)) (node (node (lf 252215324504653832) (lf 3162479) (lf 252215324504653832) (lf 252215324504653832)) (lf 35737416622121) (lf 468418346611163144) (lf 8121032777)) (node (node (lf 2214846487) (lf 14630469639) (lf 2214846487) (lf 2214846487)) (lf 4362543129) (lf 6375989319) (lf 139104127639725))) (node (node (node (lf 40134926082057) (lf 1958079) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 131953475846196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697948) (lf 50033282596890)) (node (node (lf 10403111059) (lf 3309861) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 15704457322) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 111063963566275) (lf 9445746397715736690848)) (node (node (lf 119309428007049) (lf 10200743941) (lf 119309428007049) (lf 119309428007049)) (lf 106114751766697) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 14966841503) (lf 11274616849) (lf 14966841503) (lf 14966841503)) (lf 106115288703129) (lf 62127843434573) (lf 62129856929871))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 12885606464) (lf 1384489) (lf 1384489)) (lf 12953575599) (lf 16980386005)) (node (node (lf 99516071190675) (lf 3277119) (lf 99516071190675) (lf 99516071190675)) (lf 12684992683) (lf 125907571876035) (lf 486445941139456036)) (node (node (lf 10404369013426501156891) (lf 14630469637) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3959840787) (lf 120410416439491) (lf 130857723322538)) (node (node (lf 123708011454623) (lf 15033171985) (lf 123708011454623) (lf 123708011454623)) (lf 270248416591036442) (lf 132506252353741) (lf 62129856946281)))) (node (node (node (node (lf 1335429) (lf 9445818464107210014928) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 123155503644696) (lf 11476983971) (lf 11476983971)) (lf 35738221977645) (lf 46734747664404)) (node (node (lf 1302663) (lf 3326221) (lf 1302663) (lf 1302663)) (node (lf 128105521225897) (lf 125358553464916) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389089) (lf 12913153249393756454942)) (node (node (lf 5838725143) (lf 3211601) (lf 5838725143) (lf 5838725143)) (lf 11879702695) (lf 5839118407) (lf 495453140192641062)) (node (node (lf 4093878293) (lf 12080021511) (lf 4093878293) (lf 4093878293)) (lf 4228177943) (lf 15906513101) (lf 68726792429613))) (node (node (node (lf 1351813) (lf 8389492796) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 131952670539816) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021045) (lf 123709622493337)) (node (node (lf 1204243) (lf 3162395) (lf 1204243) (lf 1204243)) (node (lf 10994736881380318609451) (lf 14630715482) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1597507) (lf 15101321433)) (node (node (lf 119307280507029) (lf 3309935) (lf 119307280507029) (lf 119307280507029)) (lf 62125695672361) (lf 119311039013063) (lf 62129454227529)) (node (node (lf 6375596059) (lf 15301640199) (lf 6375596059) (lf 6375596059)) (lf 8120639513) (lf 14027448519) (lf 139104396091597))) (node (node (node (lf 110512261243017) (lf 17249050865) (lf 110512261243017) (lf 110512261243017)) (node (lf 2751782947) (lf 109963645616186) (lf 2751782947) (lf 2751782947)) (lf 1564735) (lf 14698504347)) (node (node (lf 46730922074131) (lf 3244331) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703019) (lf 16912449656) (lf 3288703019) (lf 3288703019)) (lf 46734412128323) (lf 6778806307)) (node (node (lf 7969822186296669536392) (lf 12080021509) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7084346957107568115856) (lf 1663051) (lf 131957033337000)) (node (node (lf 35736342749209) (lf 12482723857) (lf 35736342749209) (lf 35736342749209)) (lf 105565532881048) (lf 62127843418185) (lf 7449960527))) (node (node (node (lf 1417349) (lf 3252619) (lf 1417349) (lf 1417349)) (node (lf 57727649128487) (lf 128655746220096) (lf 57727649128487) (lf 57727649128487)) (lf 864796144299262110) (lf 16980287693)) (node (node (lf 99516339658901) (lf 3195205) (lf 99516339658901) (lf 99516339658901)) (lf 15906250925) (lf 117111747322053) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 15301640197) (lf 120407060603027) (lf 120407060603027)) (lf 29140480991253) (lf 981897982156300482) (lf 1941613)) (node (node (lf 123708011454617) (lf 15704342545) (lf 123708011454617) (lf 123708011454617)) (lf 105015911211163) (lf 8855446076609772716176) (lf 62129722499121)))) (node (node (node (node (lf 1597575) (lf 9445818464106941382832) (lf 1597575) (lf 1597575)) (node (lf 55528088969251) (lf 10201530392) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311901) (lf 119311307415701)) (node (node (lf 1695903) (lf 3260687) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 138552693194836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171377) (lf 15101321423)) (node (node (lf 86871620378758) (lf 3342675) (lf 86871620378758) (lf 86871620378758)) (lf 12819226795) (lf 113263121064070) (lf 1908841)) (node (node (lf 1286299) (lf 12885426183) (lf 1286299) (lf 1286299)) (lf 34088618868758) (lf 1695823) (lf 132507057873125))) (node (node (node (lf 188423) (lf 140754468831420) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 105565196386356) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138589) (lf 123159866671256)) (node (node (lf 5570207763) (lf 3178785) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 131956428636256) (lf 102815948431523) (lf 102815948431523)) (lf 6644342851) (lf 123710025179345)) (node (node (lf 88520954912905) (lf 3219847) (lf 88520954912905) (lf 88520954912905)) (lf 91882494582086001678942224) (lf 128107132035269) (lf 57731139051561)) (node (node (lf 10805829787) (lf 16107044871) (lf 10805829787) (lf 10805829787)) (lf 31339638497305) (lf 14966972619) (lf 9298240007368016167116))) (node (node (node (lf 237585) (lf 17248952513) (lf 237585) (lf 237585)) (node (lf 3154436131) (lf 123157785346106) (lf 3154436131) (lf 3154436131)) (lf 4362592303) (lf 16980386011)) (node (node (lf 29139004497941) (lf 3211569) (lf 29139004497941) (lf 29139004497941)) (lf 4094042157) (lf 55530505183301) (lf 7181459523)) (node (node (lf 32437539397651) (lf 12885426181) (lf 32437539397651) (lf 32437539397651)) (lf 434227) (lf 58829979607107) (lf 59930565173323)) (node (node (lf 53328528777241) (lf 13422362641) (lf 53328528777241) (lf 53328528777241)) (lf 34638710399027) (lf 101553901283135817486237712) (lf 132507192090831))) (node (node (node (lf 1679533) (lf 3326211) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750325256) (lf 116561655005256) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356162593) (lf 1135030266031145116)) (node (node (lf 6641530511650192507012) (lf 3162439) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8707709976289488486564) (lf 7822338331541218279556) (lf 129757943210180)) (node (node (lf 120409073901723) (lf 16107044869) (lf 120409073901723) (lf 120409073901723)) (lf 270246767524986900) (lf 5436448843) (lf 62129722712109)) (node (node (lf 8265006124671490523280) (lf 983057) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 103366643761306) (lf 5704933395) (lf 508966138500743216)))) (node (node (node (node (lf 873787397950718084) (lf 679987) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 105564391079976) (lf 29140078370853) (lf 29140078370853)) (lf 95509714830349899919622172) (lf 52232641470487)) (node (node (lf 139273) (lf 3195157) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 15704342614) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728417) (lf 1008928926708908190)) (node (node (lf 13745439023113) (lf 3342687) (lf 13745439023113) (lf 13745439023113)) (lf 16040583343) (lf 44535120453641) (lf 7047258153)) (node (node (lf 1286293) (lf 14227767303) (lf 1286293) (lf 1286293)) (lf 3825639465) (lf 7449747535) (lf 139104127639781))) (node (node (node (lf 1237127) (lf 17248936159) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 119858847760436) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971885) (lf 52232909905947)) (node (node (lf 3422773267) (lf 3326241) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 131956697071716) (lf 129204361715875) (lf 129204361715875)) (lf 3615931174303144902723) (lf 15101272225)) (node (node (lf 119307280490633) (lf 139269) (lf 119307280490633) (lf 119307280490633)) (lf 132503030849709) (lf 128107668971721) (lf 66527500509225)) (node (node (lf 10671579287) (lf 16912449543) (lf 10671579287) (lf 10671579287)) (lf 66524816023593) (lf 16040845519) (lf 9298226494919463764140))) (node (node (node (lf 368669) (lf 141304224555201) (lf 368669) (lf 368669)) (node (lf 96218610196643) (lf 12483231802) (lf 96218610196643) (lf 96218610196643)) (lf 11732417495893935505438) (lf 14698586269)) (node (node (lf 83417800140907063963435012) (lf 3326257) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7315365933) (lf 97926681079912863791333380) (lf 59930162520101)) (node (node (lf 50031738740763) (lf 14227767301) (lf 50031738740763) (lf 50031738740763)) (lf 483379) (lf 129206509478091) (lf 486447590205374506)) (node (node (lf 87046200935750735069642768) (lf 704529) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 2287666513556575436826) (lf 132505178595529) (lf 16040943823))) (node (node (node (lf 647185) (lf 3227913) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 125357748158536) (lf 128105521160359) (lf 128105521160359)) (lf 292768064666533920) (lf 1826911)) (node (node (lf 1237015) (lf 3342663) (lf 1237015) (lf 1237015)) (lf 4228259887) (lf 1630279) (lf 129757741613220)) (node (node (lf 981886983952629915) (lf 16912449541) (lf 981886983952629915) (lf 981886983952629915)) (lf 103915996881045) (lf 7315529805) (lf 68726792478797)) (node (node (lf 3422855203) (lf 92369177608216) (lf 3422855203) (lf 3422855203)) (lf 35738222026797) (lf 6107586627) (lf 132507192074449))))) (node (node (node (node (node (lf 548883) (lf 141303419314385) (lf 548883) (lf 548883)) (node (lf 3615787041520735256611) (lf 116558433779736) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860085) (lf 5704925252)) (node (node (lf 1302673) (lf 3244301) (lf 1302673) (lf 1302673)) (node (lf 101716168319113) (lf 14227783764) (lf 101716168319113) (lf 101716168319113)) (lf 106115691421873) (lf 53332690001951)) (node (node (lf 2080563219) (lf 3293515) (lf 2080563219) (lf 2080563219)) (lf 7449468967) (lf 5839069255) (lf 7449665575)) (node (node (lf 4093878299) (lf 1187975) (lf 4093878299) (lf 4093878299)) (lf 846777897163456660) (lf 15906480331) (lf 68727060930637))) (node (node (node (lf 565253) (lf 1024060) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 123156577386536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472891) (lf 47834259308566)) (node (node (lf 1319057) (lf 3211543) (lf 1319057) (lf 1319057)) (node (lf 58827831861283) (lf 125358956118106) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595480224) (lf 53332622835744)) (node (node (lf 252219172996694024) (lf 3211631) (lf 252219172996694024) (lf 252219172996694024)) (lf 62125695688745) (lf 468418346611146760) (lf 8121032745)) (node (node (lf 4228128799) (lf 14630838362) (lf 4228128799) (lf 4228128799)) (lf 8120705081) (lf 7449731143) (lf 139104396091621))) (node (node (node (lf 79790579942186610048679940) (lf 1827007) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 12080578612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401632412) (lf 423388398255423514)) (node (node (lf 84672462880915) (lf 3326245) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064430763) (lf 138554169589866) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 827491)) (node (node (lf 6789122479188201341064) (lf 10201636888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030833321) (lf 8560262138234951729288) (lf 131957033566408)) (node (node (lf 8191210140627843104918) (lf 11275477032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101716973658265) (lf 53331750412361) (lf 62129856929839))) (node (node (node (lf 1417361) (lf 3195139) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 119859653066816) (lf 26940786663461) (lf 26940786663461)) (lf 12953575583) (lf 15101239453)) (node (node (lf 117108257235091) (lf 3309887) (lf 117108257235091) (lf 117108257235091)) (lf 15906218155) (lf 117111747289283) (lf 468429893160960036)) (node (node (lf 102815008792731) (lf 14630821978) (lf 102815008792731) (lf 102815008792731)) (lf 1482805) (lf 129206509461699) (lf 1071986469458493610)) (node (node (lf 106113677893785) (lf 15033573472) (lf 106113677893785) (lf 106113677893785)) (lf 279255615845777434) (lf 132506252353737) (lf 62129856946257)))) (node (node (node (node (lf 1597573) (lf 9445818464107210014896) (lf 1597573) (lf 1597573)) (node (lf 93469629776035) (lf 125354526933016) (lf 93469629776035) (lf 93469629776035)) (lf 35738221977629) (lf 5704810516)) (node (node (lf 1433735) (lf 3162383) (lf 1433735) (lf 1433735)) (node (lf 128104984289417) (lf 128657088397396) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744825) (lf 12913148743045081579550)) (node (node (lf 84023517438318590189256710) (lf 3244369) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819243183) (lf 98530627489893313900199942) (lf 57181181886502)) (node (node (lf 10805813403) (lf 12080701492) (lf 10805813403) (lf 10805813403)) (lf 34088618967078) (lf 1679557) (lf 110016382146554406048989228))) (node (node (node (lf 1613957) (lf 17249050861) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 11275272232) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 119311307448473)) (node (node (lf 1543675923) (lf 3195163) (lf 1543675923) (lf 1543675923)) (node (lf 96218878664867) (lf 138553095848026) (lf 96218878664867) (lf 96218878664867)) (lf 4765294659) (lf 15101321425)) (node (node (lf 101715631349911) (lf 3342703) (lf 101715631349911) (lf 101715631349911)) (lf 62126769446957) (lf 128107132035271) (lf 62129454227497)) (node (node (lf 4228112407) (lf 15301927012) (lf 4228112407) (lf 4228112407)) (lf 35737953542185) (lf 14966989007) (lf 139104396091565))) (node (node (node (lf 6198790635083801870468) (lf 17249050849) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154452519) (lf 116560715481146) (lf 3154452519) (lf 3154452519)) (lf 4362592315) (lf 122060489179290)) (node (node (lf 29139004465171) (lf 3260715) (lf 29139004465171) (lf 29139004465171)) (lf 3020251173) (lf 55530505150531) (lf 876643)) (node (node (lf 7969822190145161576584) (lf 12080685108) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8855234388183685070992) (lf 50033081294923) (lf 1925227)) (node (node (lf 53328528793625) (lf 12483436602) (lf 53328528793625) (lf 53328528793625)) (lf 101716906541208) (lf 62128917192781) (lf 7449960495))) (node (node (node (lf 1679493) (lf 3260675) (lf 1679493) (lf 1679493)) (node (lf 26940786647049) (lf 131954281152576) (lf 26940786647049) (lf 26940786647049)) (lf 1581121) (lf 16980287645)) (node (node (lf 117108525703317) (lf 3227973) (lf 117108525703317) (lf 117108525703317)) (lf 12684992677) (lf 125907840344261) (lf 130307766132901)) (node (node (lf 120409073885339) (lf 15301910628) (lf 120409073885339) (lf 120409073885339)) (lf 33538930286613) (lf 1053955576194228418) (lf 62129722712165)) (node (node (lf 7084274890716363292816) (lf 15704662122) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466222637226) (lf 5839167571) (lf 508967238281003088)))) (node (node (node (node (lf 1335443) (lf 9445818463007429755056) (lf 1335443) (lf 1335443)) (node (lf 29140078338083) (lf 138548666662936) (lf 29140078338083) (lf 29140078338083)) (lf 68723570810925) (lf 14295802005)) (node (node (lf 1695919) (lf 3293455) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 14630469718) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728441) (lf 15101321375)) (node (node (lf 86871553228934) (lf 3162463) (lf 86871553228934) (lf 86871553228934)) (lf 16040452267) (lf 113263053914246) (lf 7584161893)) (node (node (lf 10805813397) (lf 12886007872) (lf 10805813397) (lf 10805813397)) (lf 34088216215574) (lf 5436465227) (lf 139104396091627))) (node (node (node (lf 319495) (lf 2105583) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 109963242962996) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472885) (lf 119311240331416)) (node (node (lf 1812127763) (lf 3211553) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 15033368672) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 123710025113761)) (node (node (lf 101715631349909) (lf 1105925) (lf 101715631349909) (lf 101715631349909)) (lf 91882494649641645491191824) (lf 114912455598217) (lf 66528037642313)) (node (node (lf 10805829783) (lf 16107233392) (lf 10805829783) (lf 10805829783)) (lf 66524279119913) (lf 16040714443) (lf 9298240007368016167084))) (node (node (node (lf 368657) (lf 17248821441) (lf 368657) (lf 368657)) (node (lf 3154436131) (lf 125356808634426) (lf 3154436131) (lf 3154436131)) (lf 4362592287) (lf 15101288605)) (node (node (lf 46731190542357) (lf 3244337) (lf 46731190542357) (lf 46731190542357)) (lf 7315267629) (lf 55531042054213) (lf 7181459491)) (node (node (lf 50031738724379) (lf 12885991488) (lf 50031738724379) (lf 50031738724379)) (lf 3959857203) (lf 12175256455500821782594) (lf 495455339820105802)) (node (node (lf 53330676293661) (lf 13422960712) (lf 53330676293661) (lf 53330676293661)) (lf 34638710399019) (lf 114912858317001) (lf 132507192090799))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750308872) (lf 13422477384) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738222010401) (lf 1135030266031079580)) (node (node (lf 7822122132367603810436) (lf 3211591) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1433647) (lf 8412634141899923931268) (lf 129757943210148)) (node (node (lf 120409073868947) (lf 16107217008) (lf 120409073868947) (lf 120409073868947)) (lf 252230719546621972) (lf 5167996997) (lf 68726792478821)) (node (node (lf 1335331) (lf 1187960) (lf 1335331) (lf 1335331)) (lf 104466155389082) (lf 6107619411) (lf 132507192107241)))) (node (node (node (node (lf 1089541) (lf 6577340466) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 109962437656616) (lf 55528357437477) (lf 55528357437477)) (lf 95509714816837451367415836) (lf 47834326425623)) (node (node (lf 270353) (lf 3227925) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 16107044950) (lf 1400875) (lf 1400875)) (lf 141300197630113) (lf 1843297)) (node (node (lf 18143619768329) (lf 3244397) (lf 18143619768329) (lf 18143619768329)) (lf 8781505959783715651750) (lf 44535120437257) (lf 8121098345)) (node (node (lf 1548445) (lf 14228185172) (lf 1548445) (lf 1548445)) (lf 3825639449) (lf 5302214727) (lf 130307900350669))) (node (node (node (lf 1368199) (lf 17248936127) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 123157382692916) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971869) (lf 51683154083914)) (node (node (lf 3025491222364862709779) (lf 3178789) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167055019) (lf 15301804132) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 15101206689)) (node (node (lf 119309428007061) (lf 1187845) (lf 119309428007061) (lf 119309428007061)) (lf 106114751783081) (lf 119311039013001) (lf 132506789388489)) (node (node (lf 12819095707) (lf 16912539772) (lf 12819095707) (lf 12819095707)) (lf 66524816023577) (lf 8781650092566125297862) (lf 9298240007367613317292))) (node (node (node (lf 630813) (lf 141303419248833) (lf 630813) (lf 630813)) (node (lf 92370185240710) (lf 138550948364346) (lf 92370185240710) (lf 92370185240710)) (lf 106115691405487) (lf 16980336845)) (node (node (lf 83418980732527781374738436) (lf 3277117) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3984766962290204688420) (lf 97926681115943859833552900) (lf 55531981545509)) (node (node (lf 50031738707987) (lf 14228168788) (lf 50031738707987) (lf 50031738707987)) (lf 417827) (lf 120410282221763) (lf 495454789460115498)) (node (node (lf 106113677910173) (lf 1187926) (lf 106113677910173) (lf 106113677910173)) (lf 279256166205636650) (lf 132506252353743) (lf 16040943791))) (node (node (node (lf 385055) (lf 3260681) (lf 385055) (lf 385055)) (node (lf 128104447402121) (lf 128656283091016) (lf 128104447402121) (lf 128104447402121)) (lf 292768064666468384) (lf 53332690034775)) (node (node (lf 1677910035) (lf 3162443) (lf 1677910035) (lf 1677910035)) (lf 7449485359) (lf 47833655337027) (lf 7047012391)) (node (node (lf 981886983818403986) (lf 16912523388) (lf 981886983818403986) (lf 981886983818403986)) (lf 103366442524836) (lf 7315497029) (lf 68726792478765)) (node (node (lf 6644080675) (lf 98966247473176) (lf 6644080675) (lf 6644080675)) (lf 35738222026781) (lf 6107586579) (lf 132507192074417))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303419314353) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 10201251864) (lf 11208532131) (lf 11208532131)) (lf 68723570860077) (lf 5704925204)) (node (node (lf 1433745) (lf 3260685) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 119860995244116) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421857) (lf 52232909938767)) (node (node (lf 47830836371475) (lf 3342667) (lf 47830836371475) (lf 47830836371475)) (lf 7449600047) (lf 5302181955) (lf 60480119652422)) (node (node (lf 2214830101) (lf 10201653272) (lf 2214830101) (lf 2214830101)) (lf 4228276247) (lf 14027432133) (lf 68727060930605))) (node (node (node (lf 1122437) (lf 8389492796) (lf 1122437) (lf 1122437)) (node (lf 88255274414894044026257412) (lf 125355600674856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 103916399665325) (lf 51682885550102)) (node (node (lf 1450129) (lf 3227927) (lf 1450129) (lf 1450129)) (node (lf 10994520702001000833058) (lf 128657491050586) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933327044768) (lf 53332622835744)) (node (node (lf 252219172996677640) (lf 3244399) (lf 252219172996677640) (lf 252219172996677640)) (lf 62126769446959) (lf 128106595147973) (lf 7047028777)) (node (node (lf 6375612447) (lf 15033171975) (lf 6375612447) (lf 6375612447)) (lf 3825541145) (lf 7449862223) (lf 132507057823949))) (node (node (node (lf 79791760533807327459983364) (lf 16040845503) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 14967070923)) (node (node (lf 1220629) (lf 3162411) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 16107110512) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734143692867) (lf 7181475939)) (node (node (lf 7969714099905612644488) (lf 11274616837) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132504104607917) (lf 8560262142083443769480) (lf 131957033566376)) (node (node (lf 1318945) (lf 12080021521) (lf 1318945) (lf 1318945)) (lf 106115288604825) (lf 62128917192783) (lf 7584211023))) (node (node (node (lf 1679505) (lf 3219847) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 123158187999296) (lf 22542605918217) (lf 22542605918217)) (lf 12819325103) (lf 16980385997)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (lf 11879686309) (lf 125907840311491) (lf 486444291670442020)) (node (node (lf 120407194837147) (lf 15033171973) (lf 120407194837147) (lf 120407194837147)) (lf 33538661834789) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 123705863938201) (lf 15301640209) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559963) (lf 8265082710607389065360) (lf 62129856946225)))) (node (node (node (node (lf 1204359) (lf 8892402629997261095088) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 128653061865496) (lf 1351717) (lf 1351717)) (lf 68723839311925) (lf 14564368581)) (node (node (lf 1695879) (lf 3211535) (lf 1695879) (lf 1695879)) (node (lf 128105521160329) (lf 131955623329876) (lf 128105521160329) (lf 128105521160329)) (lf 106115691323553) (lf 123710025195727)) (node (node (lf 87421443301523) (lf 3260753) (lf 87421443301523) (lf 87421443301523)) (lf 16040468655) (lf 113812943986883) (lf 60480119423014)) (node (node (lf 10537361557) (lf 12482723847) (lf 10537361557) (lf 10537361557)) (lf 34088618967062) (lf 15906480325) (lf 110016824881924623630434348))) (node (node (node (lf 1105927) (lf 17249050813) (lf 1105927) (lf 1105927)) (node (lf 125905424130211) (lf 138549740404776) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 123709622395033)) (node (node (lf 1812111379) (lf 3244315) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 125359358771296) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 17248821471)) (node (node (lf 101715094462601) (lf 3252619) (lf 101715094462601) (lf 101715094462601)) (lf 62126769446953) (lf 128107668906183) (lf 66527500738633)) (node (node (lf 6375596055) (lf 15704342535) (lf 6375596055) (lf 6375596055)) (lf 35737953542169) (lf 16040730831) (lf 139104127590605))) (node (node (node (lf 7379382255801213173892) (lf 17249050817) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154452519) (lf 12482953274) (lf 3154452519) (lf 3154452519)) (lf 35738356244527) (lf 15101288661)) (node (node (lf 46731190509587) (lf 3309867) (lf 46731190509587) (lf 46731190509587)) (lf 7315234859) (lf 55531042021443) (lf 811075)) (node (node (lf 7969822190145161560200) (lf 12482723845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8855301943827497320592) (lf 58829979623499) (lf 61030211084363)) (node (node (lf 53330676293663) (lf 12885426193) (lf 53330676293663) (lf 53330676293663)) (lf 105565532782744) (lf 62128917192777) (lf 13503521126143666798638))) (node (node (node (lf 1417373) (lf 3293443) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325284) (lf 12885884992) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356260913) (lf 1135030266031145164)) (node (node (lf 117110136316053) (lf 3293509) (lf 117110136316053) (lf 117110136316053)) (lf 15906218149) (lf 125908377215173) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 15704342533) (lf 102815008776339) (lf 102815008776339)) (lf 33538661720085) (lf 1053962173263995074) (lf 68727060930667)) (node (node (lf 8264866511433774596240) (lf 16107044881) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 104466222637210) (lf 6107603027) (lf 508967238281003056)))) (node (node (node (node (lf 1597587) (lf 811091) (lf 1597587) (lf 1597587)) (node (lf 55528357404707) (lf 98967321215016) (lf 55528357404707) (lf 55528357404707)) (lf 68723570810909) (lf 118761551593620)) (node (node (lf 927837191354318982) (lf 3326223) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 15033172054) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557105825) (lf 14967070927)) (node (node (lf 1253401) (lf 3277151) (lf 1253401) (lf 1253401)) (lf 12819226791) (lf 1646665) (lf 8121032805)) (node (node (lf 1319069) (lf 13422362631) (lf 1319069) (lf 1319069)) (lf 1515577) (lf 5436465223) (lf 132507057873101))) (node (node (node (lf 581639) (lf 2105567) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 116560312827956) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472877) (lf 123159866572952)) (node (node (lf 3422740499) (lf 3244321) (lf 3422740499) (lf 3422740499)) (node (lf 129205167038635) (lf 138553498501216) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 141302345490593)) (node (node (lf 119307817394325) (lf 1089543) (lf 119307817394325) (lf 119307817394325)) (lf 97318524526761) (lf 128107668906181) (lf 66528037642281)) (node (node (lf 12819112095) (lf 983047) (lf 12819112095) (lf 12819112095)) (lf 66524279119897) (lf 14966972615) (lf 8855504637150434525356))) (node (node (node (lf 630801) (lf 141304224686305) (lf 630801) (lf 630801)) (node (lf 319523) (lf 128655343566906) (lf 319523) (lf 319523)) (lf 4228341807) (lf 14698586317)) (node (node (lf 46732801155093) (lf 3260721) (lf 46732801155093) (lf 46732801155093)) (lf 4094009381) (lf 55531042086981) (lf 1876069)) (node (node (lf 32437673615379) (lf 13422362629) (lf 32437673615379) (lf 32437673615379)) (lf 3557187619) (lf 12175328513094859710530) (lf 495455339820105770)) (node (node (lf 53330676293657) (lf 14227767313) (lf 53330676293657) (lf 53330676293657)) (lf 34638710399003) (lf 132505178595533) (lf 16175194319))) (node (node (node (lf 253969) (lf 3178761) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 119860189937736) (lf 128104447402149) (lf 128104447402149)) (lf 35738221944865) (lf 1135026967093543068)) (node (node (lf 7822230220957683957892) (lf 3227975) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288719403) (lf 8412670172895966150788) (lf 1062977070777794724)) (node (node (lf 837756402579759250) (lf 983045) (lf 837756402579759250) (lf 837756402579759250)) (lf 270245118056103956) (lf 7315497035) (lf 59930565189709)) (node (node (lf 2617548835) (lf 16912449553) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 5839151171) (lf 141303419363565)))) (node (node (node (node (lf 73733) (lf 2072701) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 116559507521576) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187765) (lf 52232641372183)) (node (node (lf 401425) (lf 3277077) (lf 401425) (lf 401425)) (node (lf 58827026571307) (lf 983126) (lf 58827026571307) (lf 58827026571307)) (lf 7121298999747529801888) (lf 53332689952801)) (node (node (lf 18143619751945) (lf 3309933) (lf 18143619751945) (lf 18143619751945)) (lf 1450033) (lf 468418346611163204) (lf 7584161865)) (node (node (lf 1302559) (lf 704519) (lf 1302559) (lf 1302559)) (lf 8120639541) (lf 6375989323) (lf 130307900350637))) (node (node (node (lf 1630343) (lf 17248805055) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 125356405981236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7084401006900703232156) (lf 51683154083866)) (node (node (lf 10134659219) (lf 3195173) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 138553766936676) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 17248821409)) (node (node (lf 101715631349897) (lf 1089553) (lf 101715631349897) (lf 101715631349897)) (lf 132503030849705) (lf 8560262142083443769540) (lf 132506789388457)) (node (node (lf 12819095703) (lf 10200743953) (lf 12819095703) (lf 12819095703)) (lf 66524279021593) (lf 1712209) (lf 1957999))) (node (node (node (lf 630829) (lf 1157563658807279808) (lf 630829) (lf 630829)) (node (lf 95668787273862) (lf 109964048269376) (lf 95668787273862) (lf 95668787273862)) (lf 106115691405471) (lf 16980336797)) (node (node (lf 83418980840616371454885892) (lf 3309885) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879686315) (lf 112713432342723) (lf 59930162274341)) (node (node (lf 10404224882845128286226) (lf 704517) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 417811) (lf 129206375243971) (lf 130307900137643)) (node (node (lf 106113677910169) (lf 14630469649) (lf 106113677910169) (lf 106113677910169)) (lf 279256166205636634) (lf 123709085556937) (lf 1080995317913600174))) (node (node (node (lf 647199) (lf 3293449) (lf 647199) (lf 647199)) (node (lf 101716705222821) (lf 131954818023496) (lf 101716705222821) (lf 101716705222821)) (lf 292768064398032928) (lf 53332690034767)) (node (node (lf 2080579607) (lf 3195211) (lf 2080579607) (lf 2080579607)) (lf 3154468903) (lf 4899528771) (lf 7449894983)) (node (node (lf 1286173) (lf 139271) (lf 1286173) (lf 1286173)) (lf 103366442524820) (lf 14027432139) (lf 68727060930661)) (node (node (lf 2886000675) (lf 102264782405656) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 102157552558725185994768402) (lf 141303419347177))))))
set_option maxRecDepth 524288 in
private def p2466175 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3196063838098c727e4630c7751045317e3038c5d930224f404c80cb01aa2bfa62dc42b139a31661ad881c98af040c0924c558d8e1db439486e098a724cc4324c5183aa2c3e5878082989f13ec3124c4b8206189261cc2d705a21202438c10307211c2e4f686c70e1627c43b687c10e2a098c1078981127a029c05180990dc21c2438387ed0fde091c0fb84ad0af214642cb82d10522312c1cb89c904460f1445e88bf11862704431886710e230e4430887911de001c02484d90196048a626c5cf0fd9312e1318981127a029c05180990e121c1c3f687ef048e12b42bc85190b2e0a441cb8c4b10ce219444188eb000e018426c80cf0be6181a625c2f91302026444788d311ea020c198850d08aa042c624c353071d1c2e624870a8ebb1d743ab85770aa931264f6884b13f2311e3ba8820987f073c22a847e8e1727b405480a7187a1c2c3b58811102a1efc3a18c3d0d8e30fc3834c4581a60dca61fcc3b13a930f638b89f4972f035c5cb470b841e27b436386d7014e028c37089f50e160e5c14882470e120e5c05480a7014a019c03287bf10221eec1d2839f13a22d944e4470b93da1b1c10784c50e16275405380a3187a0a441238c44987b27b4363820f098a1c2c4ea84d513b2132436b80a9014e019c0328c3d0f7e20443dd8c3f188b30ec3864c4387f211ea61fc7cb041e310c2258c3f07820f1c4e489c106a630e41c74c438e0a1f2c3df8981127a0264424867b13ba2cfc3134c3f810e0214225846b187e27242158c418c220e0a61fc981127a02641a9838f167e277261ec707187714144ee4c39930224f404c80fd01fe2cf2385c0a9014e028c3a18813052a150c3df824709f61c2a61bc3b106aa0fe41b84c358ed62d5a619c88100c130c605380a5094a214c4f88c2f8ede2082616c461094930ae2f68c2981ae181a613c72f183d2c1e4318b06984b14143104c23881e2092610c0d706e5307e26a86e0983b0a84152863f0c7a05540ae85530a9e2bfa47ec93111f9110e25f858109ed1106221806f0881306e42c8c190cd62e1260cc8330cda2eaa60bc37506ee0e5c1fb84a8976b178c5da4b8588722e1260ac58b0b0e1bca609c667172620cc3348b849823160c2b54c0f8b2201d433487ba981b16342794c0b8b1a13da604c06500ce02a43dd8814980f2ffc602c7b11635300e37c896c98032ffc3d68b1a97ff20cc21b8b1a97fb06d40df84a49637197c58d4bfb8fae176c4094bf9878e07ac0a64bf78c5e1b0a5fac43506fd2fce0cb8baa97e31dac3794bef8cfa1a8a5f6c96f0eea25aa5f5c2ed00e92fa65e6895a97cf0c441304be5912624a44714be38206257a5f0c23b0e7e1bd25efc7ad087620ca5e7c43d08762f3a5eec6cd0e3a2f6e282870697b31e4c37a4bd78df62f5630a838297a70fdc4124bd187822e9a5c4c3c117112f3e3d58074922b24c448a4bc1804a007c39a8bc0979b0094010860c9797107c1be4bc996f625aa44bc3c10692127a43ac08310ea225a5e3c47f0fd21a9a5e2c5cf0d4d2f0e2fa867d0c7d2f062e78524977f19ec3534bbd8f4e01d25ddc76b10452ee627786f2976f1eac40a4bb58f4e20525d5c7ab17552ece362870697631b143864baf9746256a5c8c02300422e425d6c317012d2eae3d6807497530fdc1f748ab926222aa456c93311592e9e1a484a6974b10ac1f74ba3804a00845cb4ba18fae2e7e2ee8810973b08ec3a086f497371b343844b9989e201d25cbc5ed0c112e561ff882497271ec403a4b67804a00845b34b9186aa0dd25c7c02300422e361a98374971711845774b89869212a25c3c3c106f92e1621b80749707008c010837497030f0411d829296f71b145bd4b7f8e861d044b98b7d8efe25aa5bdc02500461b925bcc4ef0df12dde281870696eb1b143724b738f3620ca5b8c023003e09d25b7c50b0c42169c38348f7925e23da5b6c5050a412dae2fa868716d3142c3104b678bde18225b2c43509512d8e4278b61886a20ca466c8b1125223325afc355080a0dc25aec35307360dd25adc58d00e92d6626a86e496af1b143714b55886201d25a9c5ef10392d4617b82a6969f1be437a858f0f5201d25a3c5b9168d2d3615f876896971b1c3b6875696931dd45754b478636025a5a2c2510e112d0e15783f09683181427d84c509852cfe0858109167b095c12c8ae595ca001a59dc86302162ce64468082966f0fac3264b35818e181a599c20f0df52cc62298082965f06741f74b2d82060e3a595c4d50c092ca6128838c964f16443b04b25906a20ca591c46907dd2c8642283ee963f1a6434b8096963b001c1108afc9637197403a4b1988ce0fd258bc42f15e12c563b1876905e2161403a4b138fba1d8a588c7dd0fb6025a587c88f161b0184585c86711052c263e08708960f21840034b058ad21d9a581c0d11603036457fc00715fb0184430893111012bee39486e295eb2bd44464af995ea231a57bc8fd15eb24c44844af385ca0fb2578c7a30f4201d2577c41f07dd2bb63bf8aeb881e208a574c4d514f12b9e287856309852b9604188651266223a571c88f01052b8625f876095bf03bc30b4add81de0e0256dc4ef04761be256cc71d14852b5656a8ad095af1c745474ad595a60ea41d2823b14352b4e1cb837d15a30e7c1d28a32959f2b3455e8715158d2b3638b871d1575) (ReplayFast.packedGroup 6 0xe32435c39f10d62722448c891010533c64f08ce30bea18a43158cf1138133ce3df8ccb17b533c64ea8cef820633b6282862499d71efc665872317b5327e67189e10bea188428289d50c5e327a671c9e100c6019c4f2867119c627743168ce713a933a64ee8ce78bea19f46124ce58f4a31c2651c0a9014e1c4c6514ce3938227944ee8ce18bea19f46454cdf8bea188a66dc5f50cfa188a66cc839164131be00b817518e92f5e2a089d496432c8405380a3010e26140338063128227d466c884b10a621444fc86750cf22f5c3e883ed07de0afc3258175003609843b0876b0ffe1e4c4f487170d8a1b8c370820f098a0a5426189c509f631ba5ebc9d107da27b40438065058608244108c230ed61dd44e48bd713d133664fa8b210152028c0448087130a01944f8883507da0fbc4ee871d19b633644f682c30f821b3400c82090a2a30bc4fc882d0cb227642f68bdd0c0a275426286fb0a8227a41338c7c99b32c841f7883507da336c3258cd899bb08ec1e74cdb8112021c042806700ca018c0bc8015002e0b0c2b58cd98ec21dac4168cc7904227e2662c0fb071d32f63bf86e0964320bc5e989f890cb17d464546af8d5e27d241dc76b0de91abe4ee8cbd13e2331c4fc8b2113a21abc4e0867b014e029464583ab0206206c2fa882510420e3c4f083f70ed61dbc225864710751abe3578b2113a232f44f888650cf6029405180ef0786053c355862d19891abe4e48cd91642274466389f919ae273423080a7014a1abc66a4cd99642274466389f91392335c4e68461197a27c405380a50112021434d8647104220943b5876f07ee20ee4f684a510761d8266bc40510492c8666389f9197a27c4044808500ce018c5ca89cd104220943b5876f07ee27b466788410ec215ac00b81791641333e32388410ec132f641b89dd198e27e405480a7197a32ec4084cbd93f21efc3e88ccb13da32f43898707104214146674cbd997a27e266acbd30949334e128839099a327b43e88810999f1dd44ea873d13d1333631f881d02a20d4c1ad89c917162732665c7d119931b344f64cc790ca022404286590cc61a6a662c9e51682275265ec0a9014e32f2661c77f104133061c88cbf90321c2265ec81519771dac4104cb98f822ce6366870690c7218c12c8b38996f0d4c1b84cb58ed620ca641c4fb190532b60638cac996703a41c14cb1879e0e02657c3c901de0f3a656c4c50c2d32ae10f8b569953087c3724c9d8ed61b82648c0d706e92d963628b449683173c3504b31843e0dc2435c0a7014a0e5c1d28b6513a12196033806310ca19e4348867690cb27644ee85ed0cf602240428985128232444f2869b193a18e43238649108a18cc4328b410c46318c07d80c710d603140fa801a90d70d9408b85ed130224f431186210c0a318c05684ad000e2184431889901b6219e0c386a290cb045c4fa85ed0cf6260449e8099130a25044e4839f06a62d0431186210c0a318c07d80ad021612b428580c7167a03141c6801b03ea21ac00389cd10ca0fbc4338425111e2cc44e84b418bda2d04310486b939217b44c0893d0132188c310860518c602b408584ad01b2001c430886910c621ac45988af02c232a423681d90d4532a64e489d1089a329e1fc83de994b17b46124c9193b227742f6867b014a028c3558c9118c6031c0a38c9e994720543d2871713d132862f68c8a993b27644ee8c910bda19ec64e8c9f9916270264ec0a50146051c64dc0c718c532660eb86a2992f094464ac32f04e5324e27d85409923276433d80fb13ba323e2f68622991b0dfc4e44c8b8206188a644c0a9014e1f443ca8810990f0cbc3f74c858bda1812641c7bf0e0d320627d854298ff1b1c63ec76d0dc531ee3978b5898f30d6c63bc5ed103931d62b6864c98e3212c4194c638bda181a62dc35b071d209e2e787f28e171414386426d8f7e1c22133c9ed0e16271410f89c904ce0fdc1368c7113a109b64f6870b138a09b4133882708da0f3a413c3f7043e27243638c63078627441fb8397041e316c215881b139a11341c6826508f1099e38589c5104e087c4e4820f04ce270462fc0ef0705099e38589c5043e2724107838313ba1c2c4e2826d104e27b4063810304cd30c626986e095fb132427e852095bb17dc5834267872e029c05281230242010c13389d50c5227940eb89d10726112c252884f186227e2136c70b138a087c4e4820f06fa209c4ee89f50e1627144f683f718c6083c10f89c915ba2704363842b139a2bf462f89e50c5227541c080c70a0a010c39885210a4615e41364c6782063196226838e98bf083c6324afd8bf231ca136c3bf043e2724109821d130224f404c843504da27444f2862913aa010c2648127000e074457e482793ba1c2c4e2821f1392083c4ec85ed104e2cd41c0482793da1c2c4e2821d0426087c4e489dd13ea1cc44ec88270d8e17b41078c5f13f2316c4e08c6918ce181c2678c5c98bf27944ec8c690bda1b1c3ba86e1184e133c4ea862f18be2702413c6c713b217b4107869d0c66181430386df018e0e041c18c5b07ee209c4fc4c7386c6207262dc13d18b60e0a638c43518c531be128870c98db031c3064c6b8be217cc57f4c6598ca09b61fb843504da2742634c6c70eee135c370426d877e075c240826d024d319e36386e10eee183430285f118b9)) (q (ReplayFast.packedGroup 6 0x366610482449b2b11b44eb899b109e2a4c3bf8d910fdd361602581449adb2f9c24c83ef06922a3c4ae80c1031e03dc5e5820f16ae213c6c24be7950a2a446a389d912ba2f9c54587411aa228dc1a9839f1b2a28140818391048e0a646b68d6f1b2f071c24f4d958e82012c14d8299041e08bc11c837506e2031c1fb814507da079418882c300ea1e746a64be797ce2764429884f10aa2a3c5498d770efe35725f3c04b133a27644ae8853109e20d45478a930efe2d5c6b4820f0f820a445468d4b057e2f9a6c9cd910fe235642df84fb0a8d36466be87050362189a6c7c20b07d9363616183ec9b170d4c6b8829a9b13040c5024d6f8082012c5028103075604926a3c99d1a8e35bc3a0899d13b225746c48a931a0e0fdc211842100ea13b45dd86f29a8f26746b78d469b131094683c49f1a0e06d408a4d8785c20fb26a3ca8b1a8e03ec429884f15222a3c549877f16ae083c1498bcb048e28dc1a9839f0721351e4ce8d471adf12646838d6f022936163bf8a929a8f2a443628743151e03ec23683d104c626744eb899b109e21545498a890efe1b8c1078bcb146e0d4c1cf8391071e091c12c82910096044c0cf8d7d1a8d360e12383909b03095c36887089aff13b437b4d7d8f8e1f245f2c08317ca116a6bdcd6307dd2bd657a80829af30afc1f64d7787de358c24f4d7586922a3a6b9c3f71ae3083c1b84d6f83760fba6b6c3f709320dc410782929ad7330c5494d698d8a1b8c3f78709041e0c7c6b3c247052135962f281e91aa9358e0d9818d03dd35862828d599ab21c1a6afc4c50b7e15026aec3f71045356e2fa8a869ab3205c3124d5790ba17944094d558f6a20526a9ca371aa308ec5e54d4f82d20fba6a6c4ed0de5352e1fa83ed03222c526a4c41f093d2ef63b587628f6b1ea45de47b38f6601cc3da4d478efe1fb43f78b570b8e0b441988d458106223446848f3926223ca6a1c07100de1eda6a0c5050c4d34fe08186269a7b209469dc1890d4534e618a82c29a6f19b433580749a6b199c3348074850b0a1c14285489a6701c4039843e9a63173c3e0871f0ede1fb2697c7170e1934b61c0837d033203d2695c6cd103934a652b83ff14d5349e2c585e69a4b1b1460f4d2186b63476226838c9a3708bc37a4bad807a2eb2646c33f0fb2204a644c029005a185a5e7c5ef16552c86174843e924726e404b488d92622232447c4bf0ad9220e4b68bcf147d11f6498892284cf277435c865913b217b44fa89e91302026449e87170d8a099c30284cf1a35099e4ee84fb0d72196432989f51a3a18c44f486c50e2e27642f680a9014e028c30284c50a8611f44258c890e86099c4e286e30ed62044440c7bf168911f64ee86b90ca6279432c89d90bda27d468e86330c6213ec69089d113d21c5c30284d7014602a426285430c0e031c284850b0d8a26040538099127a27c43a38b210c461a144418709048e223c6468291041e1b8c3c18061110224c44468083064e1fc434f847c991b260404c893d078a27240688b3c88fb091c36287171302029c0518099127a0a4410786e30f061fac030888112622234041830308fe11f41d883f71919223e4c08099127a033c59e4883818e1c5c4c08099127a1f24041888f1266220c69286a90fca1fa45ab820f1a4e01840c580d9090227241cb83809a4f0e9461c4d25813224f434f81d500c2348e3c1832d0fe52c8606386b90ca627944ee85090a161abc4c080a50146026449e80fb0c3e02b40a286a3072e0f140e789c906a62cf4384838d0f7e112c2268b211091348635c865913ba194c4fa8d1d0c6218cc4ec85ed13d21b144fa87170152029c05280a3109e21ac3038d210c0a031c26285430e8e0f1c25484a7028a10d422580fb18922722690c84f1912099c371876b18e20fdc21a84251392273468fc35506e121ae427886a9a3b27a44ec86c50e2e17b44c08099127a181426284cf17ae346e5b7870d167e189268cc32f0fe52f5e05480a309f614145eb4d178e2a1b82654c6c50e3632a2662c44b198934561c189c89a27005c0618c749a2303ec6244d0f81ae1832683c0c307dd2c8659089cc99d31f044f64ccd83ae1aa235cc6af0152029403180670d7233343388cf70ced333667489e90d8a341c33189e50d7227844ee80a5014617d433e8ccd13a232644e0881d0c460d4c07d89c901de051a666c5f50cfa3332686c3531a1717d4684c6c51039341e35786b900c6019c33a8ce913d227e405480a50d86330c681c85113e133a635c86af01520294031806719d227e433a8d030d85341602182709a07215466c89d1172a2732680c5f5184933a667489d50d72278435780a9014a028c031806719ee279433884ef0a8213ec4ee8cff8bea19f43104ce98d7227843578ce899fb141467dc5cf0a3d33a605280a919ee33a44f24cf7909a1b0a678c67d1681338e39e8bb88d731ae44ee4ca3898a181235cc6b913e9327e1aa83728d73338c35c86af00c6019c64f8cf113b2328c33b4cc18d8e1b8a651c9e10d121a1c2fa8c630c0a21ac6518cf7089621243df8cc10c3e33e61c5870e9983260404c893d0c4a141428489d50c5e27040658b3d198133de4c08099127a33dc3128393071e14241af8b3c99ef260404c893d0c3e040c4e0862f13aa131c59f870d10320e32651cca30e3a27c267ac38f167e) (ReplayFast.packedGroup 6 0x353c1fb841f0846108451b807506a613b46d44d4f85022a4438b8a8b0fc62b5c3fb8713133a27644ae86f30dea353c276823900e935ee53982810e462a423f1cdb30fc610844ec895d084601d46d082810e2636746bd47e38fc636ce1a48d7a8fc736843f18281152212943898ad70e2e20345458793151a1b346d94d4f8de61bd4271822f1a9e006a6dcc72314e5354e1cb839f1aa536de11c86f49b6727644ae876b0f6a06341f8829d0ead1f8e14087e3069235d26d7c18d09451f8e1408da10f7e1c4c6d7842313b2257421080751b3a2a3c3f18db29b5f36843df82810e2627644ae84a5152236bc53987350e5e2a3c545880d032e1ed26d7c2811b42128454887bf078e129438989d907de358c6ab8ad69b4336846d74db5855e0c726d9c3f7084a208c5494db18f3a1d842c086f29b431f846bdc2811aeb2b5c5484d6f8bea2a125f9cbf3106535a63cb879900e93576578883297cb0adc1f6488d911a020a5dfc55b0ec12c7e25083c71af52c4617282c285032f941408a7316220e5c1e383c1140a28dc1a98d6f150a040c6b04b1197ca2a441408d69146e0e7c5df8a89150a357418f833d068635d4542835308da27644ae8b1f0fde2c4469a8a9296231dac4ce89d912ba1dfc3b78a8b151a36840f1809716221a4c4244da189460fdc211837100ea083c6c1c58d0df52c7e1e88b1e9abb0d4c4ce89d912ba128425383f703d60dc4502804f041e040c6c18290977f2f941408a731aba10945498bbf0ed636845478349094e071c5428db10f7e1f445468b398a0a2ce26d8c849102219ec2df86a69b430a045398a9117ca35742128a93177e1dac6b48a3706a60e7c1fb8371041e10844ec895d084601d43bf876f150a2a2c5468da10ec2160437d4d5d8942128c18f8349038e36c45474bbf850229cc5f28bbf151e0d246ae84a09adb1f443cb85610ec12efe2e788270fda0c7c3df84a71092071c5df4d6997ca0a04539899d13b2257420f8d510942128c545831f06920cf40e38a8f1b622a240f5804f1ada1d146b44db18b9e1fc435387bf0cf621225f2cbe51b5f214c5474dad8e0a0e326d5c5230a4a12b426e4d07860e0c141c640d381a6105c1b94be5850229cc68383c7140a0f0451b8353072e11b41e889d71336215454485cf150a040c1c78391060636ac342868317c936ae3538627039a14045f24da99ae21bda6d3cc8b10360e42683cd07050229cc4ce89d912ba213c42a8a931512173c5428da10a0a34c4291851f151a01042628d4b057a0afc1308299063e209c3b5877f0de62a2a6d2c1c70d51222603089191111368e40b86e09a0f2a443f0828114e626744ec895d109e21545498a890b9e2a143188da10e8a14146988d510a3e148c5468a37098a01046a58353073e0af415f82611a0e0c7c14188271aef1dac37d4d078522083c1b8837507ee031c683814b1aed36864eb895b13361efc282870f0e0e356440b86cf0c421a0c59f4d9f8ede208a6cec80d0b16204a6cdc4171049362e1a98103073a0e426b5c0fb07210a0614083c7140a0f0451b8d6b04c611b428b83971b1536560f484a49b231b145454d8b86a60f444eb895b133635bc542810307220e3c1818d811ab2142c2848d8b034a2f926c5c12502420124064887918a7314c0034d7b9af61292477c91911dd35be3df88490cf62a1408183910e0a189a6b5c281072e0f0451b8353078e28145428103071e0e4424a83d113ae256c4cd8855151235ac1f781511ab214242858d6f0bf2186459e8d73834a1a8a6b7c10306a6188c3428b3d019202f26b5c46d13ae266c4298d91151d351e6b58a8e96170cc40308b0b11a523b649788ec89330bec17c838c850327644ae84990e82354451b83531a8e28141ce8d7306860a041fb842306e201d410784ed0df10a065428d47140a040c24c8d51146e0e741a982810e8235cc1a18a910722091c19e89d912ba128c1f783ed038e06346b78075052e13b411786f30f3a0b0a6b9c4991aa228dc6a38a05073a2a143a082810942129c1fb81c71b1635bc5484d478932354451b83530e820a044ec895d00962a441cf8d47067a0d0c6b9807509da1bcc37c879d041e08bc161837107ee0fb26b9c42303ca128a6a3c4a11ae60a6a24cc28115162a1424c8a0502062a441d58d4706922a3c6b6833d063e11b41e887ef0f7e212433d8b1f1036322a6c9c90b11d724cc4754d478942129c1fb841f038e28dc6b7835306e2351c1c8449995160a04025849906920cf45478d6d1b2635a64ce89d912ba35a43df87c1151a352c5ab82bf041e098414b4d93950a0a04545849906922a3c6b6833d063e2a4423683d105062f2c51b8353073e1fbc58fc99d13ae266c4ec87bf109219ec58f8a870bea188c310810b0e0a35f41c64d6d8ed61dfc5498d67884a20ca24cc2811522012c5458a8508da0f444eb899b09420fdc20f8a3706a60e7c24c4d47841e359a5f3c76d151912661b8820f05360a443a18247151e0e441c686c5021635f43844281950a0f444ae8d4715222f9c24e849907de35b46a88a3706a60e7c6ca8d85140a040c1c783910e820d24547831f08da275c4cd88550c66364c6c8828110761fba6cac0c1031e03da6b6cbe709320d24547849d063e2a145488d4707a22a2c6b6837f146e0d4c1cf8d85140a040c1c78d950721))) (q (q (ReplayFast.packedGroup 6 0x1e6c3794e5594fa25644ea8e3c9ca71cdc19788269ca313a42614e4f8bea20724bcc97913ea38f45614e4d82321a8a725c0dd10da227a716c21d07f60ca41508e2c9c931c4c3714e4782ba2bfa722c89d1109390e2e785229c83028404e86a69c7f1b1c40e4e3d8cda19ac71dcaf1170a20ca71ccaaf1c6f2a6433e8aa493c32784009800f0022243a71ac3551c1d38ce26d8e2b800e23c225cc4b90c0e181406885190af238aa718c355103938be43488ae8303068c05a818102bd38b63bc82dc9c57136c4748e298da22c1a713c5190d41389645388909c470764710c8731171387e26b860496cb1cc45b24e1d86aa342270dcd091531386633e8a4e9c2f28ec33e8a389c2b2a24709ca871c2319f45424e0f8bda3422706ce0d07760ec450b4e0d94360ed45194e0b87520e7c50b4e0987f226e2703c35b0719381615887649c0711341ff84789c030afc6a54dff8b9a171c5874dfd9252318449a4dfb81e210cc1bf4df987560ea44fd4df7877e010c13a4df5837207ba6f9c7b500ea13c437d4df1862a0c641064def9ad21d826f6c0950b661da44d882c09bd701b403486749bd328446988a028b6f16dc28a4de78f821d526f2c6c50eea1b826f1c9351252378636386e09ba7374c56087751575377e0158029070137763fc87ff0ec1376e0e081149bb31f045584dd78e5a1cdc55e4051814601426eac3a1074627ea6e9c76f0efe2ae26e8c1031411373e33a8dcd8336185a598c6af0cae2cc26e5c34d05d6372616f87629b8f335c410877f147d371636282511b8720743868dbb8c3a0e426d9c76113621ef26ccc6fb135308244d44c13843e2d7a598c6470cb626c403a49bd87020dfc176824093730d541d68b30936b15a426149b18ec20b943b449ad83ae0ee424049a985c208fa4d2c35b089a0e8459449a195c213c42b58760933b08745ab499986a636ea4c8c85b1825263638b8b7a803725d400d498992c226424c3c95d131926164aa898892fb25f44c3498392d226124b2c979130524d64b88934926725644994931929a24c2497c945125d24a64b689289233252448c491392a2244a487c965121d025e4a08096920b25044824903927e240a01cc027007100be49b802e91cf007447349958056366249cc3091b6501460138050809b009c026404f804e013a023c09b008d011604d80448093026c02440478062011a022c031008901260188048812f24e404b40138026025a008c011012d003e0078096803726d400d49919342006a4c6c99d003526264ca801a930f26f400d49859352006a4c1c9b9003524d64d8801a9267266400d4931931a006a497c987003524a64d6801a9233262400d49139322006a487c9a5003524164c2801a9207260c00d408d811a006a045c08b003500fe01f801a807b00f400d40398072006a017c02f0035239e49a801a811f023c00d403b8076006a030c8e700c1001e473800691b7239c46d48bb91ce22ea462c8e71189228647388a081072464041486f923221ba47fc919120923e648c88f890ff246443f48879252221a439c92910e521b6494886c91af24a448748c99252240a463c92911ad21f6494887c90d324bc43448c1925e2302453c92f114d2276497889c90f724bc43d48bf926623fa451c9331191226e49988be912b24cc44d48939262231a445c931114517fe48985fe8107225404148879126020a030c88b00c12216442806090e7221c030400790e6001a437c86f000d21b6436800690d321a40034dc18b2201d2692c7191a492cfe0198b3e967b00d459e4bf3814a2fca600c8591801218601188609a5f1b1469748838f4a220a604c0a718112f763e08bdc99571c6c6554dbf873e2e3a086c03302190cd604f83348667027c19941d9813a07620edc09d03b5037601080dc81bf008406f4331813e0cc2113c023044d088e01182228453008c114422580460892286c0370a19136e01284da89b3009426c44dd804a13722e8c0a10ba1011e00f8046808b007c02245d38142174a024c01f0091036e01080da9b330b846cc4db3814e36ca6a8c3c11aa1349e0548d26981b00b46064c0b805a302a28ac03f0a29144601f85108a2700fc2894051807201422f5c0a90bd5179e05485e68bd302a42f440f3805203ca07ac02901e903de01480f6869b029c1a6434b814e0d2a1a8c0a706a107b605281ec809b00e402641f3814a07ca027c039009d2d461658b5083df02940f74b47807e2d1a089c03b0225044601d811084bf00f412f411580760452279c02d09e503e601480f8869f029c1a741f1814a07c212ec03d04b9098601e826089ef00b427b44f5805a13d227cc02d09f109160158244848300ac12042438056090a11fc02b047d358e0528d62911f16044474443805a110a6dec22d046e0b0a430c6c50d9e1b44003822510c224c445e4dbb90320d7411186e29b670b7c1a74da983ae0ebc23d4da1833a19e40398448850311841404d7b809605326b2c5670ecd35563ca88329aa7079425445af901a16bc40a4d4f8096151a58fc5670b791fde1ce8b2c85030a046bd47e38096053a140c2810e2627644ae87e30fee108c210807515222b5c38b83490bc2355454547f78fc60a0438989d912ba2a4456b871706922a2c2528d65163d1f8e3f182810e2627644ae8a9115ae1c5c3fb8a8b1aa6) (ReplayFast.packedGroup 6 0x61c63150498316318a239c7f108e61aa2823c3271a0e1fba822c4051045410e2e786a8a083003400580090e82405a81fc0d106e53aee016802b1d7540f6110840b06e140ee15e8762a07317d42f69037921e19644c35035a0622082819c6dd0c1140c640e86d90c0940be0f584a6a05b1cc410f86e2a05703ec0e38144a0533a3c813c8bd0445409636486cb160d408e197826ea0430944137501f8a0a32e280ec14f029606d40f8501b8f2a1d8279fc5451e7e152280cc5ed1655405e1288918a02b1dfc00d50139d82088410c80d92023135c2678afe9d771dac3bf8ebaa01f06f423541b9837207c26e0c37f06fa20cc07582ef1b8140363e08706a0171e2c208882aa013088466050078f3e1e7403a500584a21b3c1c8810910d1400e077837ea0030fdc1c14fff8a0a3ff6393870c9ff714242858ae49ff310ec21e807496b720cc21d843d16b52fae41986f5033a2faa7fbc10319a53fd625e85149fe71a0c69f4ff1967a17dc3124fef83260fca7f6c3ef07ea0b8c2244feb87de0b8c1fa4fe985fe07fc1534fe787de0fcc1898b109fcb08ec37a4fe3865e1cdc3f84fe1882607442404fdf871e3f2422a888c9fbb20641b84fdb8aea13627ecc23b0f3e1e741be8381033201d27ebc9e50022003c4c14b1d84322c727eac4150f16208a7e9c6cb06ae20727e6c037161a3f327e8c40506e53f3e1e18bca9f9b168c7e5c1b115c53f261c7830307213f1e2fb84fd0c493f16064835906e52e6630b819d17312d566fd8b549f871d047e0c04b0a892c263668b089f7f0044009803a9d3b0ed474e4fbd8bee314a7ddc5ef1a553ee610f83749f6f17bc31f4fb5868e20427d9c1eb09453ec62fb881c9f5f0f740fc82cd05513eb63948a269f5707f41124fa9841e20ea7d3c8ab1e053e9619384789f470ebc6104fa18a4e12f427a4f9d8e5a3e727cfc6d510d13e7610f8c7e9f2319a47c84f9b898a3e6606386089f2f1db43f64f95843e09c25c9c0a1013e1fc23d7c7af17253e3e7c38aa712e2301a7c3cf870f3600ac01686fa8d5f1abc7c74f938d9a2ae27c8cd5d086e34d27c7c0a501521b0a7c6c037006618927c5c877008d3e2603089109f0f2dcc21c89909f0b1db43704f8383c612927c0c4d10c093dfe2828f7d8e0e205c3104f7b9ee23de67ba8c331eef1e144104f75881220927b9cd3d1cf630ca7b8c4071edf1e1c4114f6d898a32127b5c3b91ed3075c23f424b8da2092c3844f67897e160427a4f658a0a147a7b1c87b11093d8635081a70d513d7e2e6857d0fd93d7636a881c9eb71f043f64f598bde18127abc6d310393d5636988689ea713f47a24f5183ae113423d4f4f96660dd27a6c0ad02193d2e18182fb04e53d262fd86cf10393d1e22c8ae29e8b17dc310432b86561e1c3f74dff814237fa7a1c5ed0c413d0641687609cb70fe472d4f3f8b5617a279ec7930de53cee44e80dc9e730b8c3b14f378df626a43b34f3581b2318a799c5cd0d413cc656186c71579388635186a1034607642e68e209e5f172c3b887ec9e5b055431f4f2b8aae1912290c0430a413ca60ec888711713c9e2a587609e4b063c06080f29c8709441394031806e00c472189969e471b4440e4f218f361bea622c3550806311278fc0450a453c7614e87629e37028404e86a8859f101c41182cf07b93c662e285010a453c5e3c5899c9e2b15ec5874f1384a2381a788c57f0bcd3c3e1ff8f0d83ae11ea785c4d10a493c264e4800f002600444984f0789de185a782c197029d3c0e0d480b502c13c060d681a502493bfe0d88efd8d062b8a77dc6c50e361b9277cc01112313bde00889649deb391406e4ef3815a17e43114ef18b8a1a9a5f1c021003e2f8c0914eef8ac2179a776c4ef0ded3bae68f8e7304222bfa774c5f9016a188a773c8ab18653b9606881609dc716943104ee18d8e290276fc0d5024d301660288329dbb22345718ed50c0e181426b84cf1866033c6294edb8d961b246294ed98e7a203276bc1af071d3b562f885f318a53b4e26286f89da322344488869099630ca767c20b05813b36302881716b13b2e17e830504dd3b26259881c9d8f0fdc0a883de9d8b223461984d70c193b0e44688911866132c4348ec18be6034430344cb8be2132c3024e25871e341c712810c9d7f181426286fa9d7b03443044ebb8df625b2466c161119a0aa275cc6c715353ade3f787ed064a37fa75ac2b50ec53ace1fc8eb1839e11ea757c35508063ab606c83729d5706e42524ea98026003c01e4ea78f3e1bea752c0430a493a8e3c08ea18b9a1fb274fc89501b93a7610f8d1e9d37037444e88909c77197432f8e3a9d331b445724e97876a39ce1aa8e729d2b0dd4749c8170c061b92748c5ef18513a3e2f885f3160d3a362fe88689d171e3c03089209d13087c656c6e5195a0dd2743c6d30bf62072742c24f04962b92741c3f906e53a060ea86a29cff22344744e7d841e30da73dc5c90d4139e60e384a49cef1e944054e75865e11e2739c40104360dc24d6c32f135939b67368d369ce317f42fd815b15c939be56085cf14f939b63d8883305da0b8c37d87630ece13a42da8c109cd717b46954e698b7e1a82733cb4114e9228626d80db114223c2732c5f51a55398e06386169cc317145874e5f86b634aa72ecd2b1561396e19783ad08f1396644c80dc9caf)) (q (ReplayFast.packedGroup 6 0x194c0bc83f5005a212418a80970fb60b0a016c02d004e19ec35a862109f6150482f5075922e25140f081c71e2a25741a9806d12aa0e6483a847b071e0e34826847f081604240858499127e24dc034801d0012194c0bc83ef08ce025c2c982571da141d6034800908960fbc3298178a0e701b44aa83991e2a25742f68917128a0d4c1b2893f126e01ac0348029004e0034005801d001225f4224840f06e60dc406c80d120de051c0e3847b090230e4229845520ca21845b78ae3111a2c3446883330f0a20aa837c35300da25541cc800d0016002407d811503760e3c0df844d20b70fbc4894f15922e25143158c88836b00a401380090296053c0da8114922f003400580091e2a257406b905b122e25a4004800b001a01b44aa839906a63c544ae90710ca625f278ac06d12aa0024006800b122e25a43318c2312f9245e006800b00120d94036811707960d4c4aa8399004e00ac0eb8917071a11fc123831f0522405a48bc0090016003478a897d00da255464c8917130e1964487867d1311245e036895508a624fc49b84551932075c3548599110e245c8378c290bde1a3278ac06d12aa075c1a98399081e034c1b88da91872114c22a81d7127e24dc00e8c9910561aa42cc8f14a0e3103c6104ef18d063bc2837c10300da25540eb839901ae0482836c77f1055362e1288d8aa0d7330c00d506990b220ca833c7891041414e057815ea07310547b74d779aee208281bc02d00561cfc37b4deb8836300e43988dc92e32cfc647449599ae24c2036c495108a01b2241c38109060e0a2dbc4af0aa901b6004800b001a01b44be849512ca25846ed85b720ce24c466b89131bd620941fb864907dd16de33d800d00160024348890f0bea322c612894520a624ca036c00b0012003424a89610cf601b44978103001a002c0048c8b191e40da036c00b001200348378931092a19ec2db89611bb6300c036809705ea40e44b850378bea40da831c659121d25c61a9893f126e0074311862102160424355cf231ff501b60058009001a19ec0348029004e01b40ef86950d3225c40a38c250d5624ca601c67b00d200b4013800d001601b400485ad0d2e1a4c48785f5184a24cc2a086ab8c5a19c224ac6ab0052009c006800b001200ac24a893106a6300c424844b08c611944b28961022a41b4130838d071e09440818949128a0f1c148848f0289300e0058009001a1254498835308da24fc49b8029004e2154427885312d225f44b2801b20da300c66b896120d6322483180fb0216040c4a2862d12b22d042e7861b0d5241a40e38d7d028a0e341e39016a0c724fc49b838f1ae6418c6be850b1ab135ce3428d72a0d701a40368678a0ab042c3114495805200ac1c08383092a120c42446ab80520034005800900562594355894d20aa2582833c029001a002c004802b20ab41b41c0838307820f0c20f8919125e2544128810320830d6c1c8441990e6237420c4495805200ac1c0849507051aae006800b00122624006800b00121aac82089650122009c015905520ce1c4c601897504c21c944a483490529300e389802d00561ca46015067801600340048965073e0d4c232819f0f7e24fc49b8069003a01b4835895d0ce230a47608699128a077c6c0907120ce0712838cd8103be067c49f89370052009c006800b003a00240dd8173028a25441e3891904a21c3c70384571ff541ae0cf87bf191241a64b4893f003a360483489450c5a25647bf85050d061894383870f0d9e2cfa834c00b001a00244b28969073e0d4c49f8937003a045c0818c8b0c6e3f241c886250d06145c1288ffb111a032443b8049024541563559041001a002c004896508ca1efc34a906520aa261c644862b0c5224bc6778958a0ab0e7c6c081e306a6067c49f8937001a002c00e800920d2415449781110206035c0e28fc90c4a054405e8ffaa0ab00a4013862f12b21414312870f01f6094482a8144a0d30e7c1a9893f126e00a4013801d18523b044a2814720cf03ec7e48ffb0c494196016802b0e261c5c6015063927e24dc00e8fc9071e221c44688e31ef6116a82fc50512b141063df86ab033e205c49f802d001a002c00e8009005625944b085f90bda17d42fb8987121e19644be88210ed61bec4b687170e0e1c242858b3c92e3003400580090d3241a2355c7bf20ce02543ec83150fba0c3c18c905f20c60034004800b003625c4366896500da15b4835871d004e00340058009005619ec838898719121aac4b48b41168a24cc384894920820a5282fd0670fba25c43ec8463062a41944b6800d0012002c82f801aa0e3003400580090bda2622833c06b0016025c3eb85bb0b6a1f6c161906720d6418e4b890631a5541be014802b086a0e0a836c397073e377c4a65063801a002c004835b20c61184489506b80d601a4016806d001200ac835817708c20fb421287b90df541ae006800b00121934834c90f0bea2582833c0970fb625c4006800b00121f5c00d896d00d60b0c421905f20c9418e006800b0012418a832c00d00160024695906386b60d4c489894d20c3107c1f6505f801a002c00489610bda17d44c3890f0cb2330c4be505d861e0d32759c4511d65416e48790598bde181a82bc4990fe141561e38948a0a700a401381eb0c5e051a828c47f031211e2827c57919094136824847b2097) (ReplayFast.packedGroup 6 0x9a46448949070225441e2835b125e04741c7506f801a002c004896520ca21f4397806d12aa09ac6ef847b08f241bc839898690fb0034005800904d6377c016894d1c0e21f283acc8912f941ce49f801d20ea2c344698029005600b44a683810d5606d4036895505f20ccc13183cf0c5641cc0e78968a0eb06d4036895503aa07444b4862b128941ce014802b005a25341c086ab00da24fc49b801d18662c3444688b511a60ccc1318269079e045c0ed8f1912c141be006800b00122594397806d12aa09ac6ef906508f624fc49b801d09aa18343028187103617cc2f88e93110a0e340fb8868a0cb00b44a6802900564002831c6a90b32174a355c00d00160024355826b001a002c004806d12aa00b44a68c8912a20d6c6ef838f005200ac1c0838307ee11e41978949078a24bc08189889d77131c57f4ddf805a2534014802b20020034004800b00da2554016894d089a21f20dac02d129a00a4015838307ee0024005800d036a0d6c43ec913191221f2355c6ab12f93226014802b16d310ac1c14959925e040c1c94917899e1812355c02d129a00a4015838307ee1aaa0dac00d001600240da806d12aa1134489802d129a00a4015838307ee10ac43ec82512f91aae75d882a836b06d4135c02d129a0e5c6ef41b5871e03ec016894d00da25540148027001a002c004802b07060fdc23d81c7028e24bc0818009001a002c4c4406b865e01a62e787f0805b01ac004800d0016322443e806b00d206d4135896100120034005802d12d225940358069036a245c4a28029004e03ec084838b028e25640e386a280d300b448b894506a601b44aa839900d200a4013838f01f62da40a341b5922e25141a9806d12aa0e64014802708a612647e4847f01f606d2035c06d12aa0e641a98f1500da25541cc835312c200b44b4806b12ba310c75686ab071e0e34084902b04ae17b449f8937003a3b0c82fc6831ff61882815c40b06e23bc616884788d5700b4035806d12aa0d4c4b08969001a002c004896512ba17b4756887d127e24dc00e826b02120e2c4ac86ab0c412ea610c820492b324fc49b861f1dfe321449b801d12b21b442598c5292b34194386426b80da25541cc835312c200b44b48c430bda3ab449f8937003a0e4464786250cfa3bfc34188ad02c609ac64284ad167909ae06880bc80d701b44aa8961005a25a41cc8ead122e25141a9862d12b209ac229806b175217e40848cec975324fc49b8ba91dfe2b8c2e286a09753180449f8937112a40ac7788d45175140ae0ea847101ba0dca5d4c8950c0224fc006800b003a00245d480dd06e6103c205897d161a19642e4890f0cfa1a9a5d4c05b081a1204821833280d701b44aa826b08a6258401689691d5a245c4a28365127e24dc014802704c60f240358eff15c61404778902b0c4d01ae1b2806d04c60f24004800d001621f4489826b089618044b0802d12d2255448b894500d601a40148027112a417c07d8ba9028a07c40d983ef1d02112433e9062a0bf01b44aa839920b70d4c6694ba992c200b4036895507320024006800b10fa244c48b894506a601a4014802701f604240a280dd03e206cc5d4837284d700b44b4806d12aa0e6448b894506a60d940348029004e0e3c07d84fd04d6098c1e4814516d3071c0f881b70366416a27ec40d03aa11ea135c96106a601b44aa8399005a25a41c78109071a1804756893f126e0034005801d001209ac207840b12fa196448785f50cfa39ec3108b0d110a140427e8ae304a621a2135c96106a601b44aa8399005a25a41c78109071a3ab448b893f126e0dcc135847890fb25840168969122e25141a9806d12aa0e6449f8937001a002c004844d07f22da44c3905f0c5a256423d81d5039e347c1b98e07071e11e4056826504d709ac24c80dd1132227c446887d008a3c6282fc06d06ca01ac03483d1087e25541fc844d122e25141cc8029004e11ec0e3906f028d2da6036895507320fe468f8961089a381c0fb8ead06a6310c01689690bda24fc49b801d08f20b4424c8ec30d062da282dc06d12aa0e64006800b001211ec04b83f720b53d8e7b18044991332244c3402d801a002c004802d13112c6615e8b18805b0d4c036895507323ab40168f1588a63c2e12c838c9d5b0d4c1cc845503c3042c1c7402d80da3c544ae800d001600244b28917128a00b43178f0b12b217b41b2893f126e00a401381e110f22b8c28086210c4a166407d8523008a098c1e486bb02890786036895507320d4c78a895d001a002c0048965122e2514016862f1e16310c4ac85ed127e24dc00e81e110ee21ec44685010c4218942cc81090a3e1344263888518a6102c10a83709887103475641e1927e00740f0840b18853c2e391895883c30dcc1b880d1127e24dc00e8f0b18a6084410a804503c13c2e2638c8484d70c7c123802700561c4c13582951291310e58684d119090786586904f1e1506d60e38146805b0d940368917128a06d41e4800d001600244b282631e2a25742f68917128a0d4c0368955073224fc49b8029004e00740049073005a051c07d811520de3f241c88625033e0fdc1b9837101a207dc7fd402d80da2554006800b0012071c04b802d1225025e1cc844d188500b648b894503c2071c78a895d0bda01b44aa839900d601a4005800920ea0fdc23d844b109a)))) (q (q (q (ReplayFast.packedGroup 6 0x434e64289d8a1a305d41f950cf8eea1b8a866c2ab0409432e0c38f899f12174a864c90b0ba54276395909ca18f098414a4cd18152029c3b5877519a143163e889eca187029c0528c2ca18302940518085217542fe8248b0ca17b131437950bb829e053405f8114a17313145f8882082470efc0218122a16f151c7fa8548a16b1454260876084cf1b5c1334d49814e02946a450b386922032858c43915e142be21583eca15b1db43aa4dbb903636ea855c2bf0ecd428e1c0837d0332428a854c37d214f109c2148074a14b0e041be86f50df206642c790a385e201d2850c87512592c4e15e8b12a13f0fbc1fa819d05c601d284ec76d183d426e2c8819d00e93a362fd8e8ca13306340bc509786c2207284ac6691a6a2eac849c42d106542463c48c30a11f39ec35086a30b8a0624587508d90b2422e1a48814a11329c468e8a5ca10f009401186e8a10b405c1ae8868a1070184490878ca10303a407881789193155c46488b0a0ff27040088013001e24ba83ec3531a1141ee1a98399071941e63e08a40a0ef285c51989a5146141d67898a4ea0e714dc6064f45865a2c3a5adc4ad1e8900260048b5a96ab00245aa4ff980123fe27dfc0091f7d1ebe00487aea00f00248034d5d8012357271ec0091c793f660048fd897d700245f54b9980122e62602c009180938ee0048e3a97ff00245ff4ea980123aa26f9c0091be539b60048e6c9c030024700408d801202326f7c0091bdd2cc60048b3081170024045403b801200ea047c009011d00f6004803c807f002401f4bf380122fca69bc0091a6d1ed600487b49a6b002469a4d4b8012352a6b4c0091ad134b60048d2c9833002460c4c0f8012303a5d5c0091755306e0048c1a980f00246034991801226425c2c009170930060048c009637002458d4b4f80122d3a03ac00900e92c560048b1495e300245784b1780122c5a837c19d03260fc2809d01318c541967518c32a06f18b40a34fcb8b0215aa1a7c2e9069d3ee60c881769b831dfc5ab46b1909e1ac24b6c2e10581243e30389868d6300244b68435011a1ac448783c1069a0bac419490f8d6210d4004890506fa0dfc173819b1a6e370407a46b1801210d43588905121e35744b688330f5e16443db898385de0df2358c009086a24144878d5d126a1ac4225896d003600bc48188e7072e0f041e18965123224bc419876b0f5e24a4230891306b61b1c39b881d0dc61b842588e07071e0994109824d01fe02e43f788690f862242487c0090d62112c21a8905005e240c473806f0cbe243c0cb84a9072e0f041e18919125e20cc69a8d370f42260c4c389350bde1184303891301960d6c703838f1d0e093412480ff023221a435186a90b322242358c435094212941e18197001225b421a808b011a023c4828d5d03de1ac43ef884892db10d442c896d0f5a20ca658c195094925b60048cb10782241442c843510662eac3d2896c9f2309041c14ddf832e07ba6d2c19302f132c642c843519620d241a388330f4a09041be4cb18012216421a8bf3095132261cf8cb6963b16647e547a180121e6c494890515e210f43d087a30f2a00fc01c808f0cda34d458d819b130e13dc2f4890f06fe0e0c2f78241050e18142a184d5126525d60cd837e92db09040cd838292d3083c5ab4949801225224b0c4d7099e2c724aecb6f0a12156425d49558d8a25144a0895112a9256631285a30c4525065ab899d128125567428ae304de0b545864951849e3b2c384494d8202188c0d381209293216c7c84945843a25061098afe927f08641ab83748e67040c09046ab81ae1ccc35549378b7e3692441c1010d12323a194c329043a09ba43ec41310491aae10f8fb910322d62135c5bf063e203a134c5bf0a8506d60eb812080db21dc022402d864e37fa015c81b185100a62f68624804f1b3c3688868803b16ec3b0400b8606002a006c20103ee0dc2005c2f908f100264a08029001a002c004802b005a25343558975003a25b41c183f7004e252481b876b1106208c4be4027805a2534014802b07060fdc128887c803b003400580090d5625d46ef826b005a25340368955004e00ac8328479063e09a44998961003a1d0c644829b048e0f144ac401d80da25541358ddf001a002c00481b520ca11ec134893312c241cc23c895105aa24fc49b801d123232c4191895d20de41d44a2862f12d2073c83b8891110a1a0c2bd86a0a0ef0034005800912ca09ac03689551bbe419423d895108f20b54134893320e6258448c83231962257483790750bda1cc40168937003a21ec44e804701b6182436f84cf04e2092443450758bda377c135806d12aa24fc49b801d0206072c64583930c4a168c1248ed0a0e7377c006800b001209ac1af838f02122622837c00d001600241358ddf00da25548268988a02f0d7c2f9881c92a30034004800b04d224cc135806d12aa377c8328479063e1aac4ba8951048e322480b4cb1836a00b44a6806d005200ac3168cb09913009c0158743052909a6006800b001225943978269191241bc26986c50dc13226006800b0012259483282690e5e09ac03689551bbe11e41688b5692a30034005800904d6377c016894d1c0e244c411907484d309ac03689551bbe0034005800912ca419423c82d50e5e11ec016894d005200ac43e906f09a615ec3c4852512fa) (ReplayFast.packedGroup 6 0x41a2664ccc913f21ae635c84c52247277486a90d2999327d413389e90152029c410876b187627c442987231022205439f89c504a2332261dc11b13ca1ae426285cf0e6a30ec28f50dd81920dd235cc26713d21ae43798ccb13e227d439a811b13ca173c66389ed0ed63d6a806c9a907d93b2e38f901e8d7327d44ee871304ce27a476589f10d72407c4f686fb198f099c4f4876b0f36331a35ccecb0a2e1d2c13389e904761ae40448087010a3bf61cf8f088d73046c4f289dd0e26141476589f10b9e099c4f485170e9608ec29182870dda083c0448087010a3c2405380a519120d4c1fb83750d7227e45af840f139a2744230849e8d73046c4f286b90cb21aa4806811f13813b2e4ee85050e26099c4f487e10e7e332c4e283a90df6083c1288981127a1c34387881710321b343688df71d961f3c80289269997099c4f4876b0f4a331a664c7bf19961c22640c8170c0d2f5e41089f90112021c0428f09185627045eb89f1190a1314300826713d23bf44e890dd201a332464050dd904227e413389e9138a1cdc19787ef21ba1e6c67450dd8f7e099c4f486fb13521d8c6744bd78236321426285ed0c02099c4f487a50de61cf43188bd6990332142628089010e02147848c2b1382180413389e9201a1e6c3d289ed190227c2806c26713d2046c37986fb0e820a1c31890ee9903437408d8c85098a17b430080a901461c745eb900d190218c286ec26713d21d0486e4efd8236279463180d9190a30ac4e085ed1d82099c4f48981014e029404c893d08da213c88d89cd06aa2074259912307ee10045b98833095212944f687a5078e112c36a89f1138a381c1c78c53049a042c77e8e20a2470d54262826713d20dc410786fb19931e6c664511b909e1094861511781ae0e741b9511181de43161e283809f2319f431e4d4984762e1a61ec2d705a609ba482c2090481099e13389049807300c20e45078a0e1c1a604c62d0a8124168888904939311846a44905a22e27c44fc8c3d1812214c4e888210f161e243ba89ed218a377448287f90ffe1d8c36b8065104a2e541fb89cd057e3e42482c9c91382260404c8087010a24f404480c701de038c4ec887d0c0e41646198e8f120a278261ec9c91382445c4fc89f1218a30f43a183c513aa1b1441283f7200627645ac84d5041e18340638384a22f27e4043808501123c244f88c0910a6308c4e85113857e1d8a862c8210152029c3b58775218a203a604c26713f230244104e49848e348262dc44d18b533461e2862d01de1f8a604c77f19a227c24e4c6c50236279488989f104ce27e44e48c0910a627d44e883bd1c922734787c44d1e1d392613389c90d8a444c4f88cd9181327e46688e491811272613389f9222627c40438085011227244e8885319a2446c88b8f08a23727d41d5826713f227244e8911313e2214c88d89cd19a2029c052882307ee12945c4844b1e26271288dc41f218527261079113022e046c4f28981013211b40eb89dd0746040c0908c39018e446c4e4838107060f3c1fb826308f6120488e82fb08aa2344890c88d223f142c7f9511b84ce27e4575911304ce27e44fa811b13ca0ef43c4878b03ae026449e821f081e366c88d511d88f6120417d8332a23711ec2408b0d05f644664698332a22f41144118aeb139a0fdc4e888532185445638b8b5698131b5c05480a710261f44604511384ce444666189f89b47368c302510f803213da886c3530721442e36581f70dc544263b687ee98ff1ca463f51078786400a882c8ef11b11fde1a987f6a2070b5416d8480a20315ec35450ff90f2011a87ec6c50e1143ee3ba86c718c243e637183f7041e0df287bc78318652cce3b58b32a1eb103c1a983728237046c4ec864f0d7143ce0d68622a1e3104441182d5090143be05280a300c6053c0a680bf01ed43661d283929e8b0c9c7a24c5d8f0e0cb43f7411b93ba32142f6811a8d5f036c0ed81a71de5046e08d84c50d5e27745ebc0a501462f5c6318625018e03ec0a346af8d5e27d442889f10e3a21544e8811b21b227e404c893d0c5e27744ea850509a2131c31086250c0e06bc0568c5d16de43b659e870c98bb260404c893d0da220947718b07209230ca357c11b21b227e405280a30d5e277431785ed13aa317430284c509aa27a430380c70a0a189407d81451976345637986fb050e1d2a675c63d1042152c3b5876098bb317408d86af0c5e27544ee90d913f233ac05380a910221dac2f68d2513d21e4c37689ed1a56181c41480c706d20fdc68a4ceb82361abc31789d513ba141462e87130f7e332c3834c5d93ba046c35789f50c5e275405480a719d6204a08dd0d913f2046c4ee85ed138218140818625095a181c06a86af0c02026449e86350a2e2094410857d05b6018462e88f106ba43ae81a84daa1d320642849084a1cf21d448d868a9dc710447b74df78b4e3b8a681c2350705046e68189dd0bda270486c89f9013224f430386051856209441080d5098a15f44e482db0ed61dfc03089e911e21bec379820f04761c4c4e2885513a227d41dc832f1bee09d426d811b095a18925f8c4c517e124162b48904a1cb0ffc41150e381ea0e0a870c5990b4e1fb24b4c96906f9309e3628c26a1bf0cbc24050dd97ba275286dc0d71381436632986b8920b07d448250d785aa11e286ac6590d71)) (q (ReplayFast.packedGroup 6 0x8bc6f84dc183763702899c76f148144c60b683f2a25f0adc3b1512d87b218fa4fac74313e944ae1ad8b52a247094412b8222a23706ac1f250ef8216189286dc411065a11e22e5c5cb09a6147a86ac1eb0d85430e0258632a18327341c6838f103a02b41018b06a0a7190c31e81ab20a542f63a18814a15b0a74179509d86762042842c46508c63c2283cc347095141c6015880d068e34d282fc1bf01890a26015828900993c462d48f10a0130b7c1a54ffb80561ad40f48d6910213f6e05d815e9fa3073c6ff4fbf8a0a2eca794c5050e322eca78bc35b14613c3e2c1856c9dfb19f43504ecf87323192754ca5914aa279450c4e8594aa087c50c4e73837e11aa710c64d032605da6f6c06f0cf1371652c877f14a9370606181769ad70e8c7874d2d8e56135467d4d178056003c7df4cd98d8a3362687c6c51a2d33a683c8a4299b31c1c38d871514552c062f882191601332e663864d0326162433c4cc78b5215fc2f44cc5888619340c9858d0cf132de1cc83531659324601580110026003c4be4bd78a2a15142a3858709ed2eb61868298963b083c4ec49f980960a6a4fac04b053127c618c80638056018a4f6c7750efe2a6c3e88a9c93d31c6c6e244b9902e12e24f2c77f195527761db8c2093b31c546e049d58ef24022339c02b031e01d2337c66f00e219ca4e8ce411c41273640c908493931cac6264945804625124b0c02312c127163928b44938300dc7fd499d86aa3f424c0c0351d0925b604e8f28927b1b1c856486b875e41c235cc71b1339099e2dd8dec82371c6c78b40d38d8e4272054c0a11639029e2578fda814b0c4476740a3841225b2044c5450b561522043c02b0022003c009898480cf0394062406580562eb2031c0111d5100ae015846d01521ae44ea826713d2018c38987410e7a27d44e28e0d13e20cbc674825104de083c37d84c509de14dc032406380c627644ee8f6d00cd021638e87f280cf0224043808501523c24015839913ea018c4ec89dd04ce27a4379876b17ad018e03190d513f101960158089010e02140548f0913b211b41e4860d21de436a031c089010e02140548f09184600ae4fa86b913aa099c4f4806500ce018c4e287410056276408d8ccb198e43543dc402b80c627144e880d313f221ac4e88063138a099c4f486b913aa1d040448087010a02a478480a7014600ac107829b0df20f1c2628d0f138100ae0448087010a02a478483530d72275405380a500560dd41b889c1018e0fdc1e38d85198a127a069c26713d21ae44ea87410112021c04280a91e12029c05280a310421dac0698353127a27041e3829b0532083c1238375018e35ac6c2493d8112021c04280a91e12099c4f480d7192218341078447898a1bda069c089010e02140548efc80c7018c069844713f100ae0448087010a02a4784802b1921111e69689dc82371ae44ea8267177227a2069c06321aa0224043808501523c241da80d30ed627640548bd713b9034e13389e922461bca04cc6cd1689018e03186b913aa0224043808501523c241da811b13ca098c4e88981014e02940518099127a0f34128835307220e3407d844b035a034c4fc884f223612944e683f71ce6115c64483730422031c056903713b2277406c8ec30bda417a069c26713d21ae44ea873d13e20224043808501523c241da835304a20e441c681ad0e26260404c893d10421e1c06987851afa092c5a2870f0d9e366c0308885161a23ec80288e10a1a020422d40d38112021c04280a919ae3c22031c9d104ce27a435c89d50e7a27c40448087010a02a478483b50e26260405380a5014602640328063127a09441a98391071a03ec22581ad093e129c1fb884f06e60dc44fc8447018e02b410d821110420f440a287851afa27045a280d30d9e2bfa054c0a913922712054c0a9072e1ae44ea826713d2029c051823b0e820a6a4e4c9f5075202a685e89d10152099c4f486b913aa1cf44f8808700ca277489587bf0f8227b46638763139213bc37d82350582107c66c90c29393277489587bf217a2744054811b13ca099c4f486b913aa1cf44f887c113da331c3b187c90f8e1d044e28981013224f44ec85ed04a227241e189c11916040c34286250722224428486ff2109272613389e90d722754043806513920b0411a8cb70df614dc860512ba17a2744054871304ce27a435c89d50e8227144c08099127a092c1288b450e1e2064802850b07220e340d681031122270422b83c313922732054d0bd13a2099c4f486b913aa046c05480a7014a028c0328067224615243798ccb198e1ee421a90d5109e18cc1e184a8a247099c4f486b913aa13bc262811b00c6019c8918678a1a70fdc063837ea17b277413389e90d72275486989f910421dac69687130e821cf44e289f1065e094485e826ea1a727d486990d513b23db413389e90de61be4665823b13e22714197873719d144a60eb8732a1a7099c4f486b913aa1c4c3a0873d138a27c4197825104de33a485ec20f0df6131427790d29a5b20843b586b913aa099c4f486f31a5a13bc4ec4ce98ed6331c67487ee9a5b099c4f48cf390421dac664d0bd190932de00a82351a5930ee1cc8cb68d7327d44ee87230d7227e466489d11876332c05480a7172a273466c8cf3102130ee4fa8c3b13e131460e78c50a24f0e5c1be5125886a) (ReplayFast.packedGroup 6 0x2852860d0c1249e47a46e99044a4bf0f141bf525d8a66161c2f3424384860bca92dcca5153d4966007801aa4af24d449487751bc549561288b08a4a72b441cc8a6ea4a30e94530524f94ae295452d8c5514b149361aa8c76a49721644085249841e0a42914c0c12451491e1ad8e6aa48b4804565524394ba291c5388e09145d4906299858709f148fe534840f147d48f65638a8115863b2c54f523b95062b145508bdd159148e61978a68a467374c9198abea46f208c52a8405147d48d62338469002148ce562876d159148c659489faa45f296c52689dd13fd48b618d83130ec548ae42e8810a453063c0bb4b6d94fe2db454e5227865e1f043b787eea44b2a3c2f68a9ca4471b34546522195962b245628a2f243f1f0490ec6cd1389486e1288a24a433292c5278c25242f293c2f68a4ca42b3e4c909c6e51bca290410f8a28a42312342448810a41f1b9455f520d94d6482e6118a409ed329ac5588f69141d481e54192071591482655f8a2f1952291a903caa11d962b126f4cde9141d48162828a7e9f0b2b245628f85157d3e4e3628f92a407097c1065201958e30bc56151ff841a1d0412f51fd958a31fc55f51fb86fa0e0c1e280f4a3f31b1c37251f795162a345478c55152147d654f8a99153a315454d51f3947229145218a4117ba28d28f8ca4723df290c6178a40a3db0d4c59451e9a3ca2b2a860d0c1148947965648ac518aa2afa860ca431482315451f4ff783360674007801321824794489835b172a335c4c2893106fe0f0c1e0907f12323fdc4c450c18026003c0cd819d23ca064c037817f00e200bc48188e7213e0fcc22582c308c2262404391e90cb6261c6428c630bda20944108c23082215f44428c33113a430400284ad23d7312c06d51e98ad632ec8a451e7967a0e328f2c397073e0dfc4984b278ac22c9a8f1c0750ac237ba898d003226106ee0dd80c30229478642e90d4a3bf1c5c87e4f4788ae3d1a8eec23b07820e124c8c6691321476e12791d98f9a1c225acc77f0dc52c0626a8c6916b23b043068b010c09475e408880b06120b7c39f834aa3ab321430285ef152946a603a91a523512fde2f28bf697e31fb45f8851ea3a708dc1c24f6383aa075c7b151d1830e25b27e8cfd108fd391e0aa8e469ceb0eec73a51cf8886150a8e6c84b0f553ade6cd90391d6d472e512873715654726455815ea38f10146cf51c584322c1a079c6171b9a03ca8e1c33d052147062b487609dbf103c23d48f791ee22120e8c1d11dbd46fe409880b05d60d2a8dec8c1110946ee2b4914ca373004c0078011131146de1ff8a62a36b0ff46ff51b390ee01228d8ca7b1506318453e4d05877e34128d7c2e7069946b611e90a30df51b06028814b028a1b0431851ab878e07ac0a451a79062469a8d4c0eb06fd469e1bf80eb17554696219843100e93c361de8f0ca34710b45f251a187560e94500519f941e0ef453547ab98321eac8cec833233719ac7fc42c585c60b128ccc3e507c20d841b18409080e2bfa8cbc43506fa20cc17785910f6d465611786f8a32719946b44f6b865e3daa8c8c22d06f91eae3d58ff89ef33dc44468f78a31f1f5c008518d809a15028c5c2bb002146263668e30a30f0fb48c2c3f308d205e28c1c423084201d2217c42f085a01d25bcc74116f146062a78b0ea2ff212c8becc1922f710b469b4caf86fa32bc1c15081a1020e0a84ac8572129435e16d90d69de30b5c778517982f201d40de842d05660fb2858c7170e4a289a015c02b2161426e015909aa13f00ac84f50a38056428a854c02b215142560159094a14b00ac852494980562522004c02b00113fe60158ff88f5f00ac3d74f8f80563e3a803c02b200d35760158d5c9c7b00ac71e4f8780563e1a7ecc02b1fb12fae0158bea973300ac5cc4c058056301271dc02b1c752ffe0158bfe9be700ac6f94e6d805639b2700c02b1c0137be0158dee802300ac008400f8056003a009c02b002534de0158d368f6b00ac3da4d35805634d26a5c02b1a9535a60158d68983300ac60c4c0f8056303a5d5c02b1755306e0158c1a980f00ac6034991805626425c2c02b170930060158c00969f00ac5a7404d80560132027c02b009d2d1e0158b4680eb00ac03a4b1580562c52578c02b15e12c5e0158b16a2ef0b6c20c5175837a36928b9c5f10be62cf28b8c37106ea1b940c5857d110945be38b822116ae0b6c1b8516d8d8a1c5c370516b8056196c32b8074a2d303bc5aa50cf8d8e433a7e2c2ed04890ebe1d78fc4a2cf00ac7fc883322cb0bbc1c14ef78056004c77b516381920dca491c02b0d2e1a644915161805608ec7f286f90b1e428a853cffd10320e42801c02b214d2d56015900307022d54176819d0889457e17882ef07094576075915b87860dfa7c4c6a11d023e228acc02b15e21d8a58dc02b1635455e015842d16353be601580131df145560c98dc08b8b140c2e28522a2a700ac330866500e945464e688848f4300ac00780130f41453e10786e2a29b1d9c3b083150581452e0158011001e004c489514990861d828a3c44d228b0e9467a514386260b028a0c02b0cba197c7fc8d5ca27f00ac3d28d4d17d544f601584ef0de61be46e6859105de01d27fec2511ff944ee2d884c10ad544e600c8565058544de01585610caa01d289acb0d18a6033c0a980bc9be3))) (q (q (ReplayFast.packedGroup 6 0x1d0c90483c9029e4854966c2b7250b1f443b15215a562485451391ed147d489e5318a3918462a828abcc85130d41ce7fb8c909f0b49545634847963610b4602448b9816303439e87410a6614e4377826701f216342628713108e122c32a928500e9122e233846106a2122c83992cd07923e12839cb1b22ae0adc1794f8588d21184233844b0cf205b40cb864d2176159c91a800f2372261c2f68f84908f163442386910ca61184225907310721b0c0e39221244e382c8f78edf259329ac6178a6ca44f2b0c5168ac7244e29ba959c7c1190d41ce230900321520e0c1e78839026a1b0a423cc0b08c211a42c6844b098a211c8398b1b085a20e46025073879219e48398197217541ce95892211f0a206c9128c2f165228a2423c58d16da19e441c800884cf183c83940f981f2099c245c647108e1d82133c0f904ce1bbc2c684c5251e4acc3278653181a41cc29c85330e8248b4225848b25a206fc0db84650792053495892c9255d4b6e52d8cd714894b2695890c125924b4e5ca8a60a5a348b4225846b21aa45242b3908523721fdc83f448ba5a211ac8d2848b06f94b460db88390d854ace07c928f04ce48b496884ef0c2a183c32c916b25664b6c95e84652292159c9699084a57b112c2358e73257a06dc0a3828f02914b6e07c922d08961d2c02887d10ec21d8c2b382df24ba204442992bd079239cc0a552d99e1a41fa959c0f9251e4b448b5861504ce13bc2c692d90e964a0495952d984ce03e437787d10ec64b5e1718382a5a303e413386ef0b1a303483985390e821cf4966922d0b1a4b442328c070cf2064c326856725ab3c24969d14b19ae3242968c44b098a0f242358e73036e05349688a4d143e2a3c5308e5b146d4b4695892c8a59f0ea459452cd90722db48a08678a51f005c2b4928ea597195403a4d3194ea2a5c54d8d3115394b266429074a56b2e5453140f9908a03e2946ca930bda2a8207cd28d01f149e666b91eea45f321451b5077952632145504b6d833641da07cc0f9245e45ac32c861504ce13bc32786ef0b1a112c26287130e9649e42319281256a010490391f316da335c960cc2f14ad4ad61a19207104a0fdc17982c704160a441cb83c723e60d4c66b838f2537293c08189fea50346948ee5279a532112c2358313061a0bcc1fb844107020f1494e8ac3153e2a0480f8ac6a45f099c07c92990cb245ac30a865b09de193c377844b0e7e48bc92e8809012a16a4235864d02ee120c00a82c705e60fdc93c8e0b24f53d967b28a78a4f72094957522fa2d648bc23192a1253548be94c846b06360c3441c881081f3099c3778c0d20e614e429987410e7a03e2860ca4d242e1812245c48b091a1b0a83bc19d070503e62c680f91636194c32f8c0720ee4a642359229012a4302603c84f180d41de94c844b03e211ac04a8313061a223c179864d07ee3fe40a88dc120ee051c1a983df245d3e163028a8f1512287c5028f6b14c103e693d865501f23e1286ac85521a903e694c92290c9a223c04a846b10aa1b0c0f5848b090e0df407c4f858b1a49ec32a80752532112c2629221250211ac42a86c3091607ac24383851f0a2a7c52287f714253e167c28824a5030c4c1868bd305e549ee2c6844b098a19e4922819b033a488441283831f0b382c83a8c8524f610145264f678b76004a133cf851ece191c94081c304ce211c5984267981600641338012a5270b8c3b34d65856a35940084f679f0a3d9c94984e122d6196430a85330b1a3e8495a92c108ca118c963d2c70fb64b1600892c4a58f2c7c75a92c59922003c961d06b12514b068b592b390864aca95ed2bd257f297455b8a711596291c50a83f91e194af695e8a53149227fc52d8a31081e3c3295ec825257710141ff8a32a5673ad48a4922d0c9611ac73992b2a5731b1465e52b59f0a3d9c299858d0fa22b8427b861522d63ad495a92b790a63ed295ad22d08d639cc0de92b3818a022a958ce0d1baa29ba918d231165a41d2957ca5d1e2628ba956ca5b25572e5453752a994aa2e5453451e9a46620848f45291a34a0dfa7b3c58d1ece4a4427a4f85908a3e12953ca5d14e2269451752a59922495e0098011001e495a7c2cf85251b005c25f928e9f0b4a3494c916b0cb2163426284f50a663e1494d871308d64a84951cf93251748cc94552a190a61f5c7da529fa53a2af45618de515954a764128ab714e23c3450a529ba532223c007928ea533024c0de90c1911e19327c2d28d0a6645ac32c84c506360c4c1868713107220447c98747218208dc17983f72466208c7c2524b868e492a94bcc8515154a36605844325194a569198820a527110c6059291802e4a3e944864ca51b005c94488450c994a2e4108f84a513064c0de8176a50f400c1c15285856e210c3b1528387562832940c31b0ec149fe4c38989194a24ca8e3ca5b1586471c565527da34a32ca290ca7d14522a6c2908a0ea4df48942f6926ea4f728c45209247146d49e65618a81145a2a7c93bc6cd1ffd49d62c084bf09e5471e56391c7148941d683a8a20a4e72acc5589255144949c68d28382a4df1dbc54d526d81ce0312290c5050a412f8e5f18942a4d72a345428a731d962a3a934ca6314be3b2c5364ca786aa329a933c3f913b949965c8894ea4c702542354fff84a23ffa742ce85146149865238aa10fee) (ReplayFast.packedGroup 6 0x4dd68eb8762a6e70ce4179401d8ace00729b8cd2b15814dbe7658a4ea6db292c67e8a52a6d728d467e8a3ca6d3013c1e58290a6cf28449028c4a85ab1fc416a87ec86030f8c1ef830105514d9666b8a4ea6c72b2455b8aa119fa2a0a917d22f14714d86007816b26bf4ca403a535d881e29229adc7d110914cce9999359a29632445ca808697072e0c4a54daf832236ba9abca4f14c6113483a5355950a3094539535396122ac29a8ca93191e2a82658c19919614d3e037816b011a0b029a6ce4113c54d2e5298b9514cd4d265309347972a29329a2c88f26421a5c424534394b628b49a0c9a514dd4cfe8de8222a60311345365239a472289a5bad30116e94cf608489c0817f02fc01d533b889a298299bc3cf13794bfe1e0838096eb4bfc5ba52f38ec20c543b34ccf85624cdc0464b75a5e6333c5ba53398fba381299bc25b04194cd651f839f06e54c7e007931ea6671f74998d31901194c7e648801112524b1e00d92b98efe45b25cbcaa11526291c5cb8a149ea308ac1064ddda06e052c1e381f096eb3774979931f0e8a331427585330a4e14e426287130c2a45ac95c9329258e067c5ba87bf1ea24cbc55f897b13ee2a8452386c50dca477c1078219048e096438389c10156022c15a820c9ea308dc1c1838124e20fdc1cb83c5104a29745388ab71ea228525bac19f25720b243b18eb524620b8c17082df04c2022c0628383052202ac07d810f1e2e0e5c5ba8023265e297455f89bb13ee2b245508ab7148e28548b68fc9043231143c089c118663fcc446532fa656371c996ccc314a94cae52c8cd714854ca63ee82b10ec54c9e0b8808aa5732af456592b9158d2dd65ba920f0d8a2afa5bacb7514aa371c55d5237a46647943709236a5e737749795325846e0df2991c37f050e0e0a990c5b5111d4c7e3a38ddda602377221fc43f263b0b8c8ac531b85c21d8a98cd18b0ec54c5e1189202a62b0ad43b352f992fa26145ca8912a56f3724408523182ce05c498a80749bbb4be43e8858d181645ac27a8533256e4be42c687d118163da49538b3125f216347d084f50a662c7c07c87d1181645ac75a8f690c2a13144248ddd0ec6192c15882e105c60e0c78b93190116031407d810f262e4ac49188a5b089a29ba98cc00f1df2452c77b8f0912524aec74e53179e2e382c98b8a5514323a1477d5317871e11345348a1b182628ca98aceb501154c4e9148382a6232a846128a82a61f095c986cb071ee53c5e1a98f16a61736ec386530995062f6c5505307843e291a97cd2f92603196460552f9a5f214cc97f874301f2131438992fd10a64c0495287d9260b0d0440852a58d2e1a64952530190a61d0c29c8cc5109213ac3ec87d70ffa223c32d86150c9a06ec98093030366129c81b83cca607003c0bb5301a34a441c6b184a4a5ff193c60552fd89164a9a97dcd2910494be62c684f4a5b320dc4084f67957e2a0c5658aa10a0a34ba347c44d14d1122e9548825188e34a21f3c68f0b7903e607c858d091612fc25e8f671d724b6437784e307ce2c6c329842d180a4bec00992f90bd64bac41e85bca5f303e41f38b1b25ef10b463843e789164b6427484e30dde03e47b38eb9097e163497b92f90caa0f9c03a52fb86260c3417943e78caa005c233846125d619341f583e705e60d448fd91f3240e308c96452f98cf205b4975864ca5ef4b642c680f9091612fc25e8f671d7213a42339299002616b42ee92f58c9a064c33c52d981f2122c7b384c525b24bd432c91e89ecf12fc3b3922d15c20fac32681c31ecd4bd6920848b097a12fc07c8eb925ea2c6c216846700261a5c2de883d106547de8fb8c8523e94bd696c92f3898a1c4c95152f1908616f2977ca8b190a2a62975c4670d2e004a96cc48b097e03e496c916b25ca122c96c84e122d6196425e84bf01f2131475c92eaa5db0e7c51f52eb8e26119c2309299002620242d6864d0e923e4c1f583e705e6083c11b92e9a41e1b94973ca69184628fa972c2b70ecd4b6607c848b097e12f49209298a53b16f4009529988ce11a400986970fae16f290ac82123c93da639f874309e93ae60e192989a233ae454c448b891645ac32c86150cb6193c13380f90b1a112c233846108d207c490a86ef09de4a1c94e873f0bd614446888d65163e003c0438fd71a2e3c24648896500724b62688cf69009e0a3c8f9814924a63442971cc2f15953da690391f324a60d4c1c7838d01f6091c0a383cb05220c7c7b48c2f184629b294ec48b242a13bc3a580f904ce122c234921509de014432784610cb607c430a858d0dde4a1c1e4814f256219648b5929d25c329bc96fca4525a3308c565529d81f2119c12f86ef08c2112c94e83f725a2211492e88090b522cdc17952d188c2112c41c884323ae08341f98175123247b449852158916193c07c84610cb611a40f8846722d6196430a82670b1a112c26287131f4213d429c853325a20bb4170921525be1d1c14392a3029e2c7c83f80871fae3c24648839d03ae3b7a96fc2e105da08dc96f52158e86485496fc37f07e60f3c0dd9036a5a34a1c9684b1f8d2e1f6c58f52158e261d0c90483c9029e4ac490a82b70fa21d942b3800f25bb3c248f68ef8a5a311a4230846708961c4c96892a3056e35943b187db001e021c7eb8d171e1232444b292d9881e051c96c52d18e26)) (q (ReplayFast.packedGroup 6 0x2e6c387850514f913d6174831c84ef19642c680f9098a1c4c29082770e8a1384133892f254509de29086590c9e45ac30a865b003a03e4262871309ea005c00c84bf09c219343a4827702ee02440d98ca9058e3d9c11b92ff218a0e0c1fb929f091629c42268a5c9ecf3e4c3a48345098a1c4c7b3844105e6083c9744f678e920d14389885326d612943df83f71f2620949844ca98fa22b8213bc0f9003a16342908fa109ea12fc29c916b09c21d241a2864d0cb205cc00987d9055e09dc18e83f7048e20947b348058206283a29cc7d7109220142de44f581f2183c2c685210cb2193c8b586150cb613143898267270a13d47b4909f0a7214cc90481750c9605cc0dd92e526e607c40a392b119520acc1f683f705da4e7c106824727794dce98292a124ad1486327865922d6163407c84c50e2613bc27482670a4224bc9b18feb02ea4dcc15993c2a6e7006c6178934925f45ac9e692e48a431964274938509de193c07c860f04ce1bbc8b586150cb6163426287130e7e427c02881bb02ea192c0b992e526e607c40a392b1125e0acc10683ed048e0fdc290882515422a0c28293d78d9a1c32497c919131224cc49782510a0a040c85353738e264dac8f493730f7e1f5c15991b912662ce449a53d584b63d42917d22f25c94a76157929ca79b192c84f53c397a60fb2917c64b1fd547a61a3918305e542765258a1d134a297a733d34b156d00768f4909d003a13148fb909d245e194c8f4801d279a19ec26284e31cce2ad45638b411501399e92e8c85153a399c54b525d951e2a345398bdd15092d0e2168b42a13b48bc3298b1b279a1a5c34c884b24ba004c3ec909ca45f47a400e84c5245e4ede83b93b7185e4e02917c58d23d21a4433c819d032e066c00e93cd0c9203e426287130d2e1a6492e8013260a48bc83b92ef07de4f0a917c017098a1bbc271873f0c62014483b922f1aca0e146ed92a5828e0f3a917d077250e2e5c611922ea3d300749e684c509d2196495291e8a5b3311c52052a5803a19649e684e90c9e45ac26287130d2e4a9492e92d8a7a7122c55b8a7127a3326450a401da79a191c00e92f3279f1a6400953cd8c92163407c909f04cd4f2e15983f4a793297455093c798f22a4a934d26914d51aae53e8a2914822a343558a0ea6e7460c9b98074a6270d042524fb99f724c4a9e2ca7d14523414507487190e228129e1cde51a524df2347c68f14a94f0619e849f04f60c729dfca37043e287a9ded1f91532283451f93bb820644329dccaa1152617b498852d98fb24b629dbca8f190a2a729b9c2af26e54ed653d93b39532329454553b194fa2a346528a9a84ef0abc13b82f2a75f0e941d48a1a8b770abc1f645ad8b5a16ec40853ad867a4e929d5c7cd161d3fb60cc8fec995324c44948ca912314ea61a58810a74f075488e53a584b60c729d1cd411ea62cfa5a4ca4515862b2c5378b4915794b6619d92d8a60b1f644299304a74305b403a4fbd95c617e47de51f9a3f237843ba9306a73f2b0c55c8a411452087c644539d856608329cdc3531a5509de13b831ca60f4c1c5174f559eaa22429ccc40f1b3d437e5608a6b21be28a29cbc2bf07e94e1613380f9270a163430a916b1b0f400c6c39286a72b107c883539394d21dd45355391820635029c2c26701f216346058c0d20061cf41f7817527094e3e1c1813d06f94e364b2808d011e022c98f50e3883e3f3c87151e38fa2478a9c2c6ef0e8213b4801928707da0fbc33982b70566259448c8935243e006a93dcb45142d3aa653589a514512dd67548a3084cf2dd41338659181a1d0437784c5180e49ec9a153338f92223293dcc07163619645cb90c124f6383478b9357190a287c99d8b28a4f710ec1c180c70c1a269450f4cfb9aca29725cbca61190a298a35fca79152e2ce4558426781f22dd413386bf09de45ac2628713172e296c5408acb153e141467d873f145a094493d8a6f26d61efc387527b87fe0e84226927a99f72a042828ab50e2633ec5634b9781f22dd413386bf09de45ac30a858d0dde1c4c5cb873f26664dac3df87d1270a2f4c5508a8316722b129c2c34710a6129425082f324e24d749b6c1df07994dae4298fb5109216b492e535d8fb21f443eb8011058d4cce9538bd326652e5e5ba82670d7e13bc30a858d0dde1314389874b172e4a049b1932b104a4d745278cd714714d769b5840526d92e5e5cb936326670e0c6b2c82525764d745184b9787ee2e5c2204c67a716481a5cbd0c52342209452e8aa114e228541ad8c668d7f163437784c50cf2430483b8cd716da48ba133c26716ea1bbc07c84c50c9e303429385330e821cf435f864f1522321454f46bf8b1a195403a864f0d2213145cb90770d7e1b0c99981e3218235949a29279262619326b2d329163e35948dc800f22ad4cce56a93848d7f193c34886bf10aa4ccc953938b904a2084694876f271329649c3cb9514d94cce9948b1f06a20bcc15a93331c1a4a9c9c2d349190a4d5a999c8350ec2192c1c1837d017e0f3c0e280e326652e5e32786910b1a13141fb9385234a43544128b96a70b20949535383906a1d8a92dd25b15214e0654d937f990a2a329bec825158949fe007927e89270e042498382970f46945c3537b818e0e0a9bcca4915d628c2899d13314854dbe52b8a4b26de29629bbc6b50949) (ReplayFast.packedGroup 6 0x1492a22ca61184628daa21c427068a0adc11b82f2a8831eb458d543f99762b2aa1ec6a1161a165c4859436a8774b2c0b990c0a38338048e08964a5a34b44537543988ba117c965543795c6174c0e786a4a86b2e5452d5433947e2afc6118a68a863460ca0f542f8f3245aaa16c363138150ae04e809f08fd50a6897916aa84f003c77c54258b2e1c1aa11cb1b0c0e1a8c35082c9219514e66b48538a843400ca0fc3ef07da05b4a0a541d83ae4404354857922d9506e2e986a8a833028404e86a913c5505e54984d720ed505615b8074a82700dc01a870ca7ff4ffca08c7992545327638984c5193a0072a07c1d50d493ac65868c031d622b8aa06c2e11209502e8248824a813135c3c486e0a80f075435445a38b46186425b850ca80b2174a01c1eb17ed50061a9881ca7ff21742f28fb525454ff65a28a26a35b01cc8d653fb87760ef44fd53f98cba3fe29fbc35b194e3b3c0d480b516794fd63268193200d4fce1e093f295bf18b456f53f384763f6437d53f18d9e1c1a9f7c3a914561dbc51453ed9432487452b53eb847635da9f4ca5714ba30bc52c53e78326193278fc87b1e3d4f9619887f099f3141467c8d60a7c74f8c753916aa7c708e48b54b33a08a2ccc5af53e1873e28d29efc39f146d4f761d38390a79b06bc9e653db91224f663689004a79b069c09253a987522862375c6eb00394b763af83f2a31f1084579500d8b221ee277bc0eb079d2d1e2828c250e1a17b47b446c188d2119c00782c68b57463c9d843e986a628d47ff8a16858f112c23384691dee3be41638f0886f31cf439f801d0e261bec10785ab168e08f411a916b201a0fdc1bd837907d220e41fa81bb0d824b745408a91153e284c2f68ceea5bb14dc8c7c825231e4a6654185051541463e4128a2f150632de3668ffc87d30fa441b8cb6a01b24bc0ba864b10720fb41618095011a144c2614b4790a6214439f89a9168e45ac6d0883907d92d1e39f82ed107240322d5c01d0df61cfc5a38acb0b5608f411a8bd3275133163eb88108b571cfc4d485ab047e45ac951918e8b571cfc4d482e705da16ac5d0900d21a2119c2348ef6968f007437d873f0e264b7411e82352752400c20f85890b0633149e6846708d20d2c40887bf168e1f5c94c800f126a026448c53cd8e7a1cfc38983f502ea19240b988490f7e1f643eb8db51df2094429053a9925e05b432480750b124f34233846110864ea29e6c3ed10921f6416152dd8e7e26a496e85ab047e45ac8c7d3cd033a368403a84610b120fd4982864902e6463c42453cd87e60fb40b6846708c248d403a834b0fae175e2eb88108b571cfc4d482e705da08cc6f690d1201a112c233846909ee004c3eb8563102216ac72852dd8e7e26a495182e705da434470583ed0896119c2348ba125b94f1639f87f913521d8a9e1cb39153d4efe11e8b1aa77b192c1f95385958a32e4564537f803a08e437d537382ea3fac1f7864d22d64a8c0ce936b8b0619e2984c29d07d92b9e573808ea5d3007437d4d8f8842363c9ce428d93520a3411f52e5878646a2965c00f1ded4ac62f68ceca0771f5481d52a38ca24b2a94ec5670fa61d8294bc45d2625497620a8824a48300540ba80e9196e195c917c23d250d455e11e86faa1833fac8b54335911a234419a4fa18ac6004a6f6c0731bd9331669c91d6996f19342c19003125f0fbc1f98313058514e67da80748a6f28a412893c48a6728bc5658a71148e0eec8f644f985da112227bc93112ca2464163c3a923d90a3617683f084ef004c0b9864c81f31aa455a40f7a41a2b1200ec27701ee163427b801d058e2c6c07c84c509f20a348fb44f989f213dc26287131952212c3a1884900121efc7c98db5252e32149df86e4858f09dc07b858d09ee005c27c85372482110c00e84c5198a193432a82c702ee06cc36188550a650b1e07c858d04ee03dc27b801d198a3e8432a807508861934262817325ca0b1c8fb44bd846e47ea163c53910a2004c3ec884884cf128c17484a681ef455c58d84bd04ce03dc146cae1160a0b8c59240f7897a099c27180f9003a09dc8ab865f0ca612fc3268dc1002e05dc0d98c07125e1d2c31880910126054458d80190dde131416387df109220bc8fd82f301ee0a340a390c1153e296c5378a13148a113465b50c1a4ba43045cb844d190a329c51c492f89c61314389873f1952212c4975157897a099c25f801704ee00742c680f9098a19340c9817700ea19e404980910366455c9178b0505c60b7c94e885509494a762628532a45f1f7c4248855271641da8abc4bd04ce12fc00e864d032609dc2c6867909c603e426287130e7e32a4428892f90921efc4978db59442026454d4533a0ee149e8608b95172d12f607c922f1636468c07c922f16363fac32584bd245e09dc2998527163610b400e858d01f22c941f685bd055e455a25ed22f1636194c6da8277003a163407c927509e617ac25e864d02e610b4592929d07d948be6da82770b1a03e426293b7245e482433c522f8caa48bc03a529f953a30bc54d515789c613146379156a41305b484f5157a2ae05cc9e5808aa2af00448ab91b88d7b1af42524db584ee00742c680f90e7e1cf493a84f3003212f484f853904ba064c0b9801300ea1f6419d8db49ed3094450f4f679472308c531492fa6fe2ce46428a728a43))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21242258463251e13da29dc53b130939ce3e88b30930b26146b687d107d6065432c87630c9e45ac16f88111dde320e3a191b6930b1c4c29d8985032a1d24425880707d600743e8865b22d6195c75a8e732146450c55f8a7114ba291c36283f907620d5461b8c8306e6083c97c9231226d450e0ca853b1ac944de06380c504c2043c9b450a3a53a3d9e007801325f139ce1f5916b05624a124c2c1950e8614ec42591b68a770fac966916a87d706543e8853b0e8626141f58853069220446b68eef0ca639ca777ceef0d2e179a777c7d11092452494e8eee9ce71f4442994df0d222e844248f170896118c842876322963244202829d07b90fae83983ea8f1f2c6c32e83450bce20421f5d0a3130a14ec3a1819507d65374a27878f0cf6359495b478f8fa21d0c3188849245a4ffc0cd92bc87d71c4c29d8743032a1f44851898504c61d343f086910ca221248a48763245a15a41f58e73226e0b2475a92f9018a031c7b3878f157d3d9e7b392a918c6450a851c9850a761d0c0ca884b10a2513c41c883721454ade6528a92a287517452650a38fa21d84a6e85690ac2192c33c819b032e428c07d80c5038a516c97c50a39aca4ac454949858a761d0c3e8898510a60d24230881110921a5c3488eef0ec126164c29073a1462c6a4c2c1950fa226148398e0110921a5c34c903b228541ce233846928b64b3494e907323c5261642888390fa238046d083ed057a261434b86992287004c658c00f126126163e88e0128964dcc498c97d120b24c461189848a7706543a489052262300429d885323c646ec3e894df28b61d8c8a182c1269e21249828341011a19ec34885bf1962031407d9351255f1a84a2351318fa21184966876123c61584211941e920b241458d8195226246de6b292a6a263241458d8195120a4a8c6d087d1253a1d843608583283d241648290a380de1f448ac82e318e124163a4853b9bda1f4442885e5256d13de00784f6832b0654a1781950fa214ec77b890510a6537c8f183c11dee08dc218864f17120e1407781ee9def01bc8b54905920a01cc8f1490580ea510c3e894d7291608dc75a8761070615a407492f88a7700740ca87d10e92195c3278adf22d601bc482885329be469477b83471f6a07bc2ed853b0952129430b83970896118c0748ef91e26452a482c1950fa23ce43b182e1195d06568db876b0ffe20046b48797120a10cc85183c1171206541bf50a39dee535c2198197095212941cb844b10424aba77bc461284124168db890529aa35a2482d1b70ed62414a6b8821254d24163cb87991ad210a4898890521463bdc1c154df88ca1a6442454dd9542298ca6dcb95149d46dea6b91b6a9b31184424864915dd535e4259140a8a311a491a8013001e261a8dbd1b728a2535c3a4544fa89e2a0aa6bd3ff29ab067414354d38c661502a28c743236e5142a68ca491e26286aa28cded0fa24ffc0cd819d0ec624141c1541184822db29ffcded23c52636720898d02362dbc7c451b78fa21a4442886511092504494e922d0ec646dc23091a527fe028c3a4837d051e51428dbc8510fa21a4442486530ec64a8c8db82b7299f4d2454943eba4620fac23551b7853a112c32992a305c60adc1708383018e181c40d85ed242e0f748db8aa0a99b1f2487e82f90fdd532e6228c3292bb25745834f618f921f947b08ae2a9933ab444654b981a22582a59d4b32971531e2db88ff91fe2362a62c6c516ae258437054c3a49a2a7aa60c66915e152fe1d2845519e952f651883b713fd52ee15b90d0a9731974217883284170c441058260a96f142459f54b582ea023aa59c65f15e152c659f94a08dd3131437454af878210d49928b1aa29f1dac8a754ad8bd21502a55c6250a122cf41c854a9936245aa9f2c0831bfe23649f254a7a64a01d2a52c0cb0179470e12d91c2a947265414854a1873e3122a4fc3ab1421527615f820ca9374aa455f549993fe28045ca8a14a92f095c583549581660372a49c5f301b552466198c739d1e31cc583514fa29e0df2a47cc33161a223448581cf28353aae1ee83e308a205820e1c1c31d5550e6a1c83eea91b0c4c1f7548b85c62c527fdc3410faa3feaa36c2ef214551461a4865128da5164a28806503d2521403a5489843e0ed474a4fd780263f5a74ace951039521e00a80f4a90b0f0411b82909fd33fa43ae5483866630faa40c3f9076211e2a3fca4f06aa28e2a3eca5306aa28f2a3dc5f9103951e616b8822a8ef205ca3acb3f0e1951ce050809b13b614142915471946a335c525546f99ae28daa36c65106920f0442e91a5094151ae6238ac2a8d3335c52d54678c1a181406c8c6aa8871e64a215465884e4c92a31ca41080a295aa30c4071045517e4108abea8b74a74a2d8010850f066c5b6828706fd46ee00c91baa8bb2e545cb944f09aa2982a2dc7d52631516642e8b88990715a42618c831bdd511e5298cd71479247611582b505e51e3e4bd89bb15062a4c52386c509aa31ec30282190be617c44348e8f1b46247443b860d0f1e035ca235457808a1492a2ac3c703d612a224ac4951225514e2b489b0a8a321740f18b88a89f292c5ca8a5ea89b244c045808f007200f45ca82910782021a613cabf1506309c549505fa6e6417c007544b8ad24a7481d8276a26344c403a5449a0760042a23c0450af6) (ReplayFast.packedGroup 6 0x1104975880797be2c6a27bc64f0cb20fac22081951f261c4c27b8e0d0cf6242c3a1934d100e25ac5138a99275e09448ed8dbb8e1a36ec695862321f70d741af89bc92171c4c3a4890b269a25ac53d8a99167214146a08f530f9651d2706c4f7065219641f58441032a3e4c3f087131c1a1d0c403896b13ce289c5348a990776476c1288b450e1a1efc6dd88491a56112c1ae835f072626f608589c0900f1c4c64e8adf079e37e44de90fb100d3836389874904c6242c4b589e7135629ec55f8a69155e2a6459c87cd0f960e9443e882510420b6c3bd8b0d11a6520c571490ba2d6195c623823728ca4a1c1cb83c5100f031c95e44f78cb211041f581951f261f8455c89eb135e25bc5358ab115362b1464e84f70a2e1d0c56f8a29100e467c50786850d06075c08d941d0d52174c484890b111a2c341918fe089ef2a6c3a4916b0cae08dca329287072e0f1406384f69b430044009892888830fac0ca84410e862c04706444187d61104580cb1b0f5a4bda220c71308820654580444188821d0c32c93688883193c32c81951f261c4c220867b269a44dc987867b269a504c623896b14f629a45578a99147e3d4c2828c25081e0ec4575870d0bf21df4006930c88831c4c1948659032a3e4c6d08440a5cf311c973444195722b145208a6b156229f454d8fbf07621efc7ea8849089644dc3418440a6f31de435c50c18c924302987c97b14e22a0c5238aa126223dfc2828ead1ea617e43e590eca26f4d347c98ab9158a29044d7896f156229f454d85051faa3d4c612870d0bf24c3a194c84b10a206547c987e10e2644dc28b874326f24eac4c6832912d6279c4d58a27157e2a2c5348aaf15324ff41dd91db04a217b441288211bee30f443e93b38ef6523a194c8510e86212c3898c4712f626ec4fb8a7115262adc5509417145e0e948ed82510e1a0ca42848c77202e0d744e689c1110a1a14740498d9f262ae456289eb12de29ac5588a8d14522a6c1d294090bda046c128898d0e1a187c1c9887d08a63f329d5c7430ffe0074428884b0e262b7c1e78df9137a031c8a492bd21f64b324dec9bd070208c48b55379a26e1d0c4259369832a38369b48e0d2866311c5238aa1145e0d4c4f45369958a29049a8ca6b081e4e7a97eca7b15162a6428285ed25624be63868389103944de4258851032a3e4c3899137184e4bac4b589e7135629ec55f8a8b14d22abc9778a992766209443e84d117b61a14341882105b64eaa975cc4715262a0c26a9076a5bb095c1c64c2795722a3453e84d527012c067c9943301ee311c4bd89bb13ee2a4c5418c27148e1de458051378e92214442583eb032a45ac32b9137046e51949438397078a031c8a492bd188e4b365348aaf153244a450652bd94e22adc55091291429452627b8a9aa26f212c7c9871301ee3686a198c4712f627dc5388a83148e2a847df850506a63ab43e5870d0f1f20742fb85f9167911067c98ab9158a29044f589af12de29ac5588a7d1dbe424483d825918a10fae22086530f1e1d0c1f584410cb21c4c0ca8f9316362f7c7068f1726ae368463b8a8b146e287c7048a609b433c5c52a8a4d14325224518478f87d6110438987491b421a5c34c91370f1d450e5398a75249a28d23c7cb1b0f5a1e3a89bc7bf0fb200440078013237224cc7df89289b430fac3a484410cb21c4c0ca8f9316360b243d68bdf15a23c5c63a878f0f7e368453d8bdb153136865c18da118ee276c4cf8a9b14722c0453a4da1950a3efc5394c75812602543eb846b10911e5e981801318e911060ca84410e864bf2220c3eb0f2e44dc34881951f261c4c6d08abf14e229745498a83154217b45b78fbf0f7e110289bc64f0f2f065489b848b29ba450c3cb51379b4244dc8a1c743254d44de0ca8f931b421c4c55b83eb15422b1452e8a7113ee26ec4bd8749150614145ed870d0f7e1f2c3e68fbd148e45ac32b8345088219ec34b93d30bce0f14077915f102111064fb89bb12f6212422584409f7b0d541d883f91d6620740068fbc9b4306542454b55944e29a44d28a54900f29ac5588c99141d200658687cb0f9a2b8a3cbca930bda2afc5958a8289ef29ac5589129141d0fae0ca884b10a23e4c3f0871307d6122c4bd89bb13ee2afc5388a5d156e2b145498c69154241dc2f684d5099e20745b78a8306c20d8c3a18c7318a628bc48491db1c5a50dc3428edc87d70fac0ca884b0cae122c5388a5d254e2a841d2835b089a2cb450a80ef078a2d52220c3a506b63ec467a43eb90961ffc40381951f261104389848b12f626ec4fb8abf14e229745238ac507f2382461b835513aa28bc1078743289e2c04549916b05e60a7422683dc832b1f440ca83eb0ffe20043ca8d690f2e13dc6d08ff788c250c26d0d4df0ed63fdc34b8da0a147428c6485131878e129a851d14b208a3c226d0c197033a12942318da09fef537c4248463196136868a59085208a3242658c1930c9a159c6488c8380223fda27bc3eb0f324a8c1f584f71ad205b43e88795032a320c85186990d2e368432383ef169a119c9758cb0a14719346d092dc990750bc1f5498588ce3804046453ba6f24aec41144f787d635a43ca876b032a196c6418d65184d0fae29d91310a760fac0ca84f68a73101474e44f790a635b43e894df28b6193c32d85391dde1d0c2ed8b3129be)) (q (ReplayFast.packedGroup 6 0xb6c986877b0d9a4c3c8248c7706b61062987ca4d1ed2381a986cfbf1452206459452fda0ea0ea451048718dd64a84389873d131a112c39f944f29ba2084412852726960fdc16d8d29004a15f459c86cd0f9a1f2ca098ad529a22d1c43e8685161d14de389873d0e7e1bac950844b00a237b441088251aca1dac23284631e2e382c83a92f70fae1bec107823f002a4a2432685a91022484424790bb0a6e39ac7b48870a5ef3c24202914aa5431f443c992ea982f20e4099873d0e7e1bac300864f0cb645ac32b87b525ee305c93bcac5145e2a0c93b8aa0982f04cc37587b50e7a1cfc389898d22ae20941fb88210f6a4bdc164844b288e3594236834708ca118c78b8e0b20ea1e5c5c192a10b7e16a437d92af0d5219341078685038e062494484a901560f3408b81d9116a225458680dd0ef6305c52052f78fa24baa977c8531ac94bae91692138ec60ca605186fa82670ca458081328e17119c58d86491fd504ce09983290e16248c8fc903ba07635a40b68b18a383119c860470b82660ca45658abd24262a7c9b9870b0ffe1fe48e0946aa42704cc1948acb157a119c23492cb28d6309e2b393e7184d47e65619077159545c62b394a8865304cc1949137957a196436290cb953e424654885ed20e7316452d50198f2a41ca194c13314b62af43628a9f06520d6c78ecc7715210ca60998329157a2b2c4298a9f1e3a1c2c4919019158604cc83bcc47157940663ec8b308e171b143854f1d82662b2c55e832908ca118c965865b184e51aa6ddc5f90d0a2cf2613cd6925390ca60998a5b159629bc1ff8abd18c20ca2385c71310921efc5ed8709150209443a18a2c865304cc5378acb14b62b0c3e8844d06b606561ff90e507ba1dac78e41338e2606547c9832910a604cc6138a8b15322ae42f6870b1a561a4497e835b0e8629542309076984f04cc19481951f26309c3488c011b76118480c92eb0e86424280cc85310921efc3898a9b0a722f6c514874314f93efe5468a9b18f2295a613c32918020ca47df846102661c4c0ca8f93184e383480c90910cf64d34623897b13762a4c51785ed191e4de48ed8b6f0752042c4f4835d1db942464298713188e14e45174c278e26214c7c987e113d625bc5468a9b158a2ac49c08c27281217b430384d50e862dbc514811b0a7219ec35190cb0d413efe1948c011b7704cc38981951f2636ec7068c47278e29726ddc9eb135e25bc5468a9b158a4e0452b94090bda20842678f75206a1e2c220c361292104ce19481951f261104099864f0e172a644f3896b10a61c4c5578fbf14aa11843858a7b0e86289c83b867b23b60ea41288dbaa0ef21243df93fc8e17279c4b588530e153efe3898fbf14f61d0c5138dc3875209441ad8dc29fab112c4244fbf93ce25ac59c8505124b1f2c38684f786b620742fb85f9167e2cf43428d4082670ca427b8461026611044298659032a3e4c3898c47145e430429cc881109113de0ca865902661d2428b84410c023e4c3898c9d0a7229745508a2f26f2249456f84f71429249651789f712f647e45239307076a40b41aa91710eee207447685f709b104ce220832910a619640ca8f930e261d0c4c68133124a1184623897b15062a84385cb390a0a1efc3e5870d109219ec9d141338266091c6238a830e162a82492c1950652214c32c87130e8626342208f930a7225ec52e8a83148e2a8459c850506aa1efc3e5870d103a17dc485867b167e3502485c97b1092112ca584539988e110632781950652214c32c8ac515362ae43008f930fc21c4c64e84410e92145c29c84611216107c9ca8aef1ac612943fe94d8921728a408d896f13d6290490983b5043e40b46cd89510f122c34030892511e2136425884ad16de1f3c3834539945219645628ab914ae14e45208adf141e13de1df835b13d1110619488530cb206547c98ab90e262a6c562874314fa14147df90910e1a1efc12381331482110423088490cf644da220cac512de26bc4f58a571b361102099c349078245ac2188237290a2e241c28133009d11061aa8fd5103a30cc1f5c5f70bf2525a194c1951f261c4c194844109ee201c1f5890b20ee25ac4f389ab151629a454c8abf18ee21f497e8743144e4a8c128882105921c343bd850922a141de48583eb0d220ca4220880709ee06547c9871325de4a8c1648c4712f626ec4fb8a7115262a84517941720ee0e945a284cf0f7e21244f4844b139a413444252ef92160ca4220880709ee40663a192ea931b51cc4e9490b8652110440384f7032a3e4c3898ab913d626bc4b78a6b151a2a6c5629409203229f43a18a2902364e04267887d22a231da1f5c3290882201c27b81951f261c4c4858743131a0fac33d934d25ee25ac4d58a2715162a649fe92ef23b617b464787cb16b634ac08589cd11214bde33d8c47269a38344bd89bb14e22a4c55b8a2f282e17b46478e8123b64de45b7810b161d0fae4c6890b0e86145c27b8713065211041b283eb032a3e4c3f0880725ee25ac4f389ab144e29a455793fd157e476c3e58825104221f416d93b2a5ef1c4c1e88c471c1a25ec4dd89f714e22a4c55b8a2f282e17b41dd91db26f22d145b787bf1092112c8268eb09c1b311c550498d92161d0c28b84f70e260ca422081950fc2201c4c6490b89ee1c4c0ca8f9325fa065419484f7184e) (ReplayFast.packedGroup 6 0x18043a285170e2609ec52e8ac515921f044dd897b24662a841ad881d23ca1d5425885f91b0238ac053427d85060df213dc0f7252a054e327837901ee1d143a3885f091a2afc3628c9d1592195c2f4883504f503365508ab7157e1b1438385090a163a8c87e89f7137625ec1ad8d8104b22cfc59e93e5111a17e40a988bd11d202f426c80cd0446483a13dd16b06860b2432b849115422adc52e89bb12f61c4c4d885690a2a09f40cf8c090ed60bc417282ef299a2e1c523839f04f6127c0e381df0d5228546228dfe84f70b244fb89bb12f60f1c13d8a151ea22474055897c9813067c048916b1362192c2b482c90cae29744fb89bb12f63ad43b1897d014602ac93e8a47073e247450a8ba1821e019a48ec35b020631141c88fc91bfe095c35089c10d063fc213ed16b06861244648932905620c74178827d2781124623184651921123607b87470e8a0de442f8713091a12423ffc343093d124641a84908ff3004c007801125851246248916b0cae26c42b48cbb104a0fdc1a18091123a1d8c04580a324fa4cba248d16b136215a428a849119760072248c6570bd245ac1a1882507ee12443b582e505de2e1c85193c1063a09f66ef827d181112464d8856926321d8c99480a3001e513497b448d90be118c2328491091a004c0078063002224a401c801b0d8a49245ac47f594b2439453645378096324a1bcc53701ee0de42d5d2331f2620849e4453781ee0de43a287470e26193c7c9885f08da1804919851704c645ac94582c910422b2455f8a5d158a1f043ab87ef127a0a8c1989105014d0de607b87db0ace0b1c2c88db2858f159c3ed876082672a4c5508c2b148d03de099873d01ee2a041bc82c70cf61fd492d42c782660de45d080f70e7e16ac29b82c717421f443c98cb68a6f04cc39e80f715022a7c282873f145a309c29b45ab97421ffc3fc85ab235232de589944b0ec64b2c15f8c168b571ffc5d0929d23510de6099873d01ee2a041bc8a9f0a0a1a4434c86970e7e28b441b8d6d0a6f32dc561437981ee296c099873f145a0de4603934086f303dc1bc8a9114b604cc39e873f145a1bac3898537153e17b42d58251134a29bc29392cb29be1efc3e885208b57296c3eb88492542397c561453781ee2b2c52d88532555149e3ec846310910de607b81330dd60de456186cd0e7a2a0439f8a2d1ffe2a7a1bcc7d10f264a8437d8849269e4f1207bc1330e7e1cf438980f7174214dc33d86970d321fd477793b106f21ed40b6852708ce0fbc1fb85aa8a4f004400991b9001e149c4994eef8e7a1e4c81d9449002649fa3facba11ce62d1c1bc4537826603dc29b873d0e7e1c4c777921923520b1e1bc87a70f6a1fd4637816d10920b1c91a90031fcd486638981330e7e1cf407b85371dde1f5c8d48849089611841bc876b0dda1ed45b688210a6546a63ff83789ddf1f443c98b1328961d8c94e82bf182e46e40078903005e24cc48c88e7130e141412883a90bda00a461281af1ffa1c3c40c86d1200a341c2d38890982f11a49b9808a8a6f14dc5d0c84b108d14de5a3853706f12d1e3d4916a8a6f1f443c9942881ef04cc39e871301ee19ec34b86990d2214dc3d2884b18e22c6c32e82e90bce2e84408453781ee1a44099873d0d321a5c33d873f0dd61c4c29b8b47277235b49d892191dde305c93b91a90682209441083f70ed6129425093050786179c03881eea35346a48dc52778896118c97e91a9801e4ecc77c4eefa762513c29394dc9adb1f443c98d6d1dde1d8c98c93751f6a42fe98282c0968f39cc93b86910d321a5c33d8b47182e3bdc9a7916b0cae1ed41a384310bce0bcc9ae8810982f209441092af25ee1dac2df930497431efc3ec91b9001e00440098f7f12652d1e6b28ef7269e1ed437d4537906e03da293c6cd168d03de09986eb01ee1e946388b1b05da1bea07bc1330e7a1cfc37587130a6e42fc42487f50fb21ff43e887d70df646a460b88490fae1f443ec87bf0a4e4a8c07b8ba11f070bb47c140f79b6a427498680f6a6db06cc0c693028a4f149c9b48bd326d7129425083c31ac619340cb936aa6d32094977c3f725de4bda293cdb5131a427429380f7967203da8d4cc170df64d3c8d4865b0cae2f4c3cb92ef894a4db425051a9a69e359285fc1330e7a1cfc389885110a646a49e392a7289e53744c692ef0a4f4da4293934b1042209401285050afa0b6c69486cd1672504c3868b470f9a3da485f8efea6d35374412936907ee031c56a8c63261d4bbe42981330e7e4bbc95353c78266214c39f92a702661bac3ff86fb25de4d3e11e916aa3c7269450b51a982661bac3ff86fb0ff2214c39e873f0ec61d849e280a305c208242b491e3011a4d3c8b580e7018a067407d8ad5289e53749588a4d26764c3a29bc1330e7e1bac38992a10a6e305e52e8ac5145e4ecc55045378266305c8d48536a7671b346e14ba1a546195432887a9068e2e843cb51a9a3521bac98653ab835e439a9b4d2fd213a20949b48d290d9a14145ca870d04a22862986d2a30f52455a8d4c6eb2542112c39f8f171c164bf4438d30d1cd64c3a29bcc171072112c099873d0e7e1bac38986310a6e4a84438846523514da61b2882526d20fdc1cb837ea35311b41b28ded104a0fdc9b483971bf20dfc8d492292747160c3265369a5fa26345d78821104a))) (q (q (ReplayFast.packedGroup 6 0xdf4071828f29a508be11b932902a6003c8fd41dd9636197c98e8d5c819b03dc1178871244203dc0ee80cd045e1bac13e92a28b7316e42da84c3011d2dfe04980910fbd21c60668741045e03dc91d80cd045e1bac07b8de6857729645258a4f17ba295a117c1dd019a03dc15d8b330dd62dfc3ee822f1922195437d91af106a210c9518f83254d08be5bf87dd0f7e077406680f705762ccc32786eb0e2620d4421865525461bec16482e7047a382c78b822f104a4bbc9958b9310421e144128e0b257621c25fec6fb047a4a8a5bfc1dd019a1bac5bf86558caa401a5bfc6fb0ec60b849514b338fb6054c95149ed8c9a4c5499342bb83ba03343758b1f254507760ee82bb0f7e033407b871316661d2c28b89ed24421b5c9db8825104200942be82db19622dfc2048b93185e22144768fbf0d9e136a061c0c32746344a4f6c2bb01ee077459987bf019a1bac4f68a2f243a2b12599c0cd0e82077437580f71bce481a438cbaf131e2864526824b18ee4124599432b8c6646320eec0cd03ba1d0415d87dd0fb61efc389832b12f626ec4fb8a5d192228bc0cf824b106a210c550853906b60ea41288b29200a1c3c22b850b11210cae06681dd0e820aec3ee87db0f7e1bac07b8713106a210c1958cbb0df6028c8d78b050ece15844388235047a022c03a817101ce03140ce810f17fa0f3c1bf4e299bda3512195d14b002600448dc800f11ce3be4481802f00363dd4410832b04961e141ad83a9138a2cce802888490e34da46b24495a0422862117ca4f166628e20eec0cd0dd603dc3a593e30e26098c15d88710dd61f6c3ee80f70e96144c4da849519761bec11d8d6508ca1bac07b874b163e209441083f70ed6345437d822f0506453424f856103ba01d224ad3eb092935162b493f523752c7e11c8ea68577033407b82bb163e35143a092209a8b03dc15d8ac915062c7c5628bdd15412c7e06686eb06360aec58f8a2f0752094452e835b156e27dc4dd897b15262ca4550845908ae17b41c88109103a335636786d118a6270477f8620963f0aec07b80cd0dd61c4c1318741063621c65418aa10a0a2b2455b85cf13ee26ec4bd8a930052042c081810926c6148c95b84c7008a1a0c59e88771c521c3215dc0f7019a1c4c66a8b1f0e820aec65888251eea4edc4108871080e00942be93ef07a62dfc61789eb135e28a454d8fbf27b22212438d2fd196220849f7835b10e132c69f68a590f82295a15dc0cd163e1d0465886eb1a8a2084412876b07ee1d843b192130df615842b482b1057602444d48f5100ea0234073837f018a0f0c0894d4581ee03343758d449963024c04a85670ec232c4803501582a20f9258fcb1f01ee1d2c06686eb1bcf20843b586fb047609ea58fc0cd0dd603dc58f8513136a1d2c6a293f31bce119423184949bcf033437580f719aa35146f380911976484a6f3c6eb01ee1d2c58f8513136a4fcc6f384949ea34c649b0808c9bcf1d2c19e86eb164e19e40cb8193033a4f0424f864d0ebe345224ac011001e12526a2c85f109232ec9754b1f812a159c0a987690ec20b043ce80190a2317ac2888b1e99ab033407b86eb063627b2604c6cd1bcd2dfe54e8ac1276628aa4f6c27d22d50c6e32d916b200e4c6c753427d90421dac37d823d04f749e4960932a82a7159c4d840cd819a193c62280f702a603343a3827b04fa193c715831b252a1f7424681e325460d0c66a431b8636218e232848da296004c00891b9001e261c494835b1c1d09f63ed929484f703dc0a9884904f638aca6f84630ff109ee07b80cd252a194424640cd84f62afc604827b14ba03dc564874704c61d1413e87bf06b6180455f86c5156e27dc4dd897b0a2e1c4c64e8ea321fa1c1c550850b0a12451c59f8259019a116467a94a10756291c56f8a14819b2afc4fb89bb019a22343c188e909b245b213ec27b157e1b1452e815301ee1d1438988491542112c1ad8c9d0cae09f42488a71074a2cb450a862d15be185c52380c71d0509f655f86c5159212349198ac50f821d5465c87ed0a9613ec2df85bc84f7054c07b87450e8e09f494a827b10861f6c3ee8e2b050e1fe40cf8713104a208466b83f7080e10245bf886315322a2c51f8c6326d6031c141849284f703dc13e827b252909f607b929501ee405485187dd0ff2067c42187bf02a61d1c7a8846d04c61c4c41283f704fa4cac6e38d4484fb0f0413e84a090c71efc36290fd0efe27b43c494130e0e27bc619850b10c5351652a898f14b2272c5298dc5299a27643f787ed05ae0cc42e38d44a14703dc80a8153109238ac23184650ff1405632b92950fb612362b38db282a7405455f86c5091a21545388153152629744fb89bb12f61c4c55085ed16de428c8a3c35b228d428e2678c84a0771dfc8725015891a21547a8c0f71c55111658a82e308893bbe8a5808719264392715d2a9104220946e2877f07fe29b2246c15301ee1d1c13187130c72217c236848d1f2648cc7158ac9157e29745628a930f8253348f28c690eaa1d5c3f687ef0b2a16dc15088ff91fe0cc2715c0f7252a123641a848c996f1e0c37182d10fdd324e0078011202a24a2246c153091a311655f8c098d8a4f2248ec3c12521123607b815304f709ec3a34379a44a3162143ca551986296213dc82507ee2c9c33c8287265d054e07b81531f26) (ReplayFast.packedGroup 6 0x3c6d049b99442298c4dc8a389e270e9c7894f8586b62952714c5051ffa28a26e5c5b116652ff617382ed09492c7e3df8bda83bb2dfca6f412f87362912066c71301ee03340ee812f158e2b0c58f87410caa2a02599d1550c992c7e0668a2d01ee04bc3898f85158519563e093c2825f077437580cd14b604bc6038a6f163e04c64d28a2c825f44dc0668acb03ba1bac52d80f7025e46343a58a2d026219545fe86fb148a083c1d9c39b16bd04c652d8acb0fb61f749658465145a04c46658ded1c52417428a832b03be4b6c1e18835094d04c68b58ea7041e0bb4173823d148a2d7c1cb83b3093e077c509412fa26e077437580cd01ee2c9c18d918d0e962ccc8ad92cb1b961194a6f8855199619e4714819d032e064c28a849f038a0cac09781310a81456e18d8b2708c6212442a8ccb0cf238a40ce819b0a2a0cac8ad91bba5b62b2a599c56716664bd28c6c0cd03ba1bac89b8acb27e64b6a89bc0cd045f4ab456541dd819a07748fc80cd226d07760ee8e3b2319077606680f7158e296c53781dd226e478a0eed20f03ba4014066920f153e296c5378a4507f20d5455e89f3136e19645489253089a08bc8dd520f819a29bc55e80f714b62b1c81d8aca83bb033455e86c514b607748fc8659241e2a42909c0d92971483e1ad8c77153d23164628222a3c72af4561876d21ca2b2a0eed18d1c760772117c109071d07768c68b1b0f463ad40668a6f0cb22a4455e8a5b01ee27cc4db81dd1e8215a44b280ab045e2a7c52283f92377318c06c8c8512c230ea117c6590ca61d141178746a353118c23292caa31b033455e80f7158e42b66618acaa0272c6c41691569f7f4894560918914853b9e5208c3714d5344e51486cd143e28849268a16996b16d42b64cb194da26945154b9795362cb450748319562075c50741bd94b2292c52b901f149d03360668653037a1bac58d87b122ae03dc0668b970ca606f4375883116361ec4603871319621bec1078ee714da286c92a8a6a90632c6c3d8937e837b03dc3a38b97019a1c4c0de8831109e19642368263163647dc21b94af05921efc31c90ad196a3e4c7df8d1314813efe7df87550eae1fbc3f685750b2a0a8ca6383309a27009455c89eb135e2a3454d901316ad20c607b8b970e8e098c06687130cb22c6c16491f7106210ec11b8d12906347dc41890aca253002c7de4fbfa44a38c45214edd94aa31fc52c41bd81ee1d1c5cb80cd037a3efc76e5127874a29aa884ca99153a24f4851c7c115393f565298a49149e44a44ff4fbf909e0f048cb4edd837a03dc3a380cd163610ec11b82c90cb2098c5cb871323ee344e89383651f263b747df837906b60094689881d09623f542f68a99133e0e3463f825720513f5654291bb19e93b760128f9314aa263c52c89cb14a6293452b8a4f242e1db426787c11b0253345848b6f1dba2cfc34286229c5f31dc53148319e2e344c71741bd972e03dc3a28747019a1c4c32c8b1b0cba197c0de876b106220b417782eb109247dc2258f17215a38bca6f84630f2e164c7ea83970952377c025829104c200540bb864d0a960e7c5208c0914853f560128f93221238c42588cf51d5e3b0463b86031532276c4cf896106e933d64cd89d719ea2a12717d1f71f262b448848fd5290212647174fd5804a3f52717c02507f238ba147c09324c506f606681bd109e2ffa0dec0cd1636196407b8b971f261c4c0de82f51e2e2b445c191f722120a3c7eaca6d14d2264c4e78a61214629aa147cf931e2e46a48848b83051e0fe44178fd51c5d442651b90b598ee28e2717c47b28563e4c61b8373030e42d4718837907ba0f7c30180b3054a068454289c1197106f6066865901ee2e5c389918d1e2e2b445c191f72212196478b91a90cba197c3cb819f163618e414783f7105e21240de864d0a9615b42558e2f147e2904674893d148538be225847b1e2e2e0c7c98373030e3efc71883dd07be180c05982a502c2266c7174fbf9f263efa8ddc50b197146a652a898f14b2272c5268a57146229243b68ec1188653128c6c0cd1636196407b8b9701262b442358849105e0a3c8fb510994da29a44c989cf14c229ac51990a3a146298a147d0ad1e2e344c14750b5957226bca5c8a8ca15b009452a898f14b2272c5268a571462293c851d01318fd158e04980170ac605dc3265015947e33a48848a42972f033407b8b970e8e1e6c37586fb277e26a43b18b1b05da2c92773cc3723c5125652c8a1914920cbc24a4b97819a2e5c3758b1f963e2c6a5cbc0cd0ca6033471d8b969c6b3b9c7814b979c6a03345cb9005906a450277cc29d20292e5e0668b1b0592197c32c874d0c7240146ae83f71e2e2b442208d1307be0f7477c837106e607e40578183119a29a44c989cf14c225845cb48cd88f211ec17b81a11199401641a8e35819a38d471dc84f1c753e0e3628a3e9c6b033432c80f70e8a08bc06686591e2e2b442208d131c693be651f8a371c1e28e271acb1b0cbe1e8ca45828e9a27110499d844d0d1e383c5314871889a021a220ca55149a383c527428f851e29a45308a331c6a298a147c2c9285609f451f898b146e252c51c86c50bda32148268c771c3e133c220427d86aa30dc1fc9481041e0f7418f90ac845f450458d865d0cbe20b44178237003a3ad411780930bd242d44da808b0706)) (q (ReplayFast.packedGroup 6 0x4b461b28d649f1f44346a7c7030c49111e2238d4f278e18e43628abd0d9a3e3ca348aca82cf48c40b390069a9f111c32992d0875b18bc2f28d4e86ef30cc4428b07118203441b98377075a08929f2c79310a21f44424880b0ec24bac2f292749e1b1144653444794b64f1c3628abd088e301c786537f960e22cc474937f0af2173c26d53c79522530c52d4bb78bc22eda9e2ce1f16062c3477ac0d90c0d2c0e3c1822116ad111e52d8cd7153e296c1b284471502141455a8a91019a2b2c77a8ac7160634b4565929115793bd652d8a9120323bd266ac81719a93e260108f8892831c6c4a04cf98e4633e26eec04b1bb905f600a817c803f027400f4d058e7634128aec43322b949563909254a78717bc3214e6d8cb239b25efc85717be34d29e0c6671709479e1c7810b0212479a4aac71b12a93ef601a8fbc9d6350ac7584f899c823e22847ce41211d44d676a91349283421c4a04cf592b633d28c6c013263d370e3928dc29adb4a746b6505f82ea417a6eec62d1bb912e601b84b893db2c144f65179807246321f4c81907d105f68bc817c9333421c4cc50298e2a533219ac09f06693d8e0119028803f007c7b151678e6a209a853c07322cd3fee12890a684ab1b4412a4c938026324a35bc6b71ff5309e34b8c26a773212c63a51e980e647a26c3c0731b0d49be300926ea3b71b348ed4b598e522d622e5c72b0b951e8600887a0a0e321748384ecf86a63b3a9dbc3b109f926163ee8984a7670d0ca42524b8f5a492a7c7c85b1f1d149e4298526a4a70d949295139812a44e22dbc5750b6d3e1e42d8f86a13306cc84c4fcb897e3f2a84dc2f121354e9e5868c3315c6095458349f9878e27e29bfc5ed18521a84354868503b14dd67af84daa6d70b4416c8c390d3e1fca9b4cc37041e0ec475983550e3a0fe41b980d901a2267c4ed895f1a3e141c54c8cfb153638c465c8b090be2003462988f515c6168c894c5c70d41141e38e916f298a08643c08ec318661f1c2838b069d17027404f848099f71e6c37a486b87620fe44cd89d712b62a349118cb91612142c8944447888e21ac0668a91156a2a7c5228a6f06aa0fe458193691e6a33ec3628e8b15794da69298a44a2c71a1481fc1cf0d4509563e482550e1133ee3a683f906aa18e467d8e8b8f3635c437a4cfb958e0fe41aa8a91153e27cc4db8977159e2af481f8cfa9a3f1f24005870899f70fe41aa85ed06e6347c1108219297233ec3c094c499f730cc47e8b070a121562609c7c715c5156625d86210d061562581cef51521269e56389f3136e2b3c55e876d298921ae67d886b299e304c55b8967134e278c54b8a67147a51f455983ff076231dc8228ee306e61b3c36887851605304e8b194cf18262e545234c138c720d541fc83b119ae25ec4dd89f715420dcc7578eb301a2304a4aec0d10bda387c8b7821929720184619890712b9304e2f6835518ee1b3c368886d116205846098ca690d73c34522444790d640642234c059d1645bc00181071d852e466848a68888f21ac0668b91129e272c52d8a4d131e293c90b8a4914ae28c41d8884b1e2e310c75690b514aa1e946028b1b190a0bb422350b58d9a1c5c70f916f16de30cc4468e9d8f9a09645cd4b9190d63a745c88a3306aa29ac3668e2e97232e4452086cd1e2e42d25c8cef506aa0fe41d88c3706e62e441aa80cd26d2276c4cf8a9b0d9a212c40e860326d64c6c54c536b8e2e45bc10c8c6928cd4da61aa8c771f2644fe425931a9deb2b0c36694c314893a7643580cd15222a2451b922306aa20745308a8506aa0fe41d883731336256c3f0884b24ee045c5ec913f15152f662fc8c3707f20d541d88e9d22de086456e889911a24e9c06e486b99f62f643f08cfb1dea21aa5ecd36917b2458a94ec79325392f6688c874d0fc203341aa83f91e1a0ec466b897b137627dc55085ed186e0dcc621820f01a23a2c5ec8abe9d171c5c70f916f1d1653129b4d44515253bd608b8ef522320d5466b8aa11cd62b12786ccd715953bd65488a9312b6275c5428a61146e2a341d8904507fe0d543bd877d1a563dd41b985f91de921ae786936910d6458e5388cd7146521ae43591199aca291a786ca911526256c4eb899b15122a145308a37140a2a3491183b1208a0ffc78681d706aa1dec3be844f103a3dd48b185f709022c34775911890d70d544355369942a335c4fe486b90d60fe44ee8acaa5231e6c37992910de94d861fc8c3aa6bb1e6c9df86f4a6833e4c40e426989f609a2997c23d0de927263b689c8a64f0ba498ec8150b5e179a98dc65d0f4a2faa98ac8ab02c136266c48a84a61b429411d829b052e0cf41304add8bf22b72852c23521494bd63818394a5e7163437952ef9a562902961cd2b141d4aee56286cd27914ade6958a56a55f083c1c252ad8f263322955c23b21894a4693a928ba5e649fe0518766a4f313ec2df853ea4c71134931527794c2281499d8a8524c70d6c1d18b2c81eb03040c780f4a19f1c6c8674975886625d292dc5051a59496651b8a3f1a4a28d27caca69143609447ca4cb199622962924ca3f0eda290265ac017196a1932809d01324334fe4602520f889a4fda8f1c00f1251304e2278cd487370e6c6094317862e0982099c1331429463601f808f2959456e51289a514cd45560089258a26f0b9c17483829b43) (ReplayFast.packedGroup 6 0x3bc1c2555b8d221a6434b867b279e46e400793f700223f5c64880870e46141449a88e7005e240c7be8f730f961f348b1888c87e31a4434b87d908ce0fc229dc7750a753ef63e58fbcaa171f6442983411a4d394638b8da09c530d1414d82ef101d379e6238c67953638a453e42b980220ae491a83ec8a271a4433d955b22d6195c32c85132ab2319c6f3861504f64694a854de7aa1a379c3a545138c9245ac34b8513246a4f2a289c6970a26556c3238e510d3224cc8e0800e93130f148b04933926a006c4c48ecb1265556e348867b0cb2556aab6cabf148e40b4517556b82e23c3aab4c73514f5559e56390ad15791cae3958abcaacb2b245178c8714e1558e9c594992ac32a849318a70a3fb47f4564555f8752289a730d44f09164d344bd89bb156e2a8453886a30d42458c0ea85c91cc1490e2459243157d0e6e55e8acb145a296c1cd8a44aabb3484533555ba4662084aaccac9156e2d04541555794ba329c538555581d255329a8d23f25b34d4496c5553904a2afcaa8ca47260e32229a8cc4726a1553e2f3880eaa6b2b0c55e8775159537f655f923f26690fc68b586570c920abc19d85e72a6a0fc26e0cc911e12103c6fe4b33966615b478780711b815536943842705c20fca6b5cac91ad629b260bc01702ea305c089954b8c220312088c46902e60442aa1d5432175552632c80f321824dca2c3cff50b0d4f3e34b93cea8d351a44c28f092a8f1f6c8b85545801e004c01c5543832e07c2a34c09328d155060078013003554fe10c8adc90e321c48a54bad851e11ac0328bac866f0ac419b831caa7b039430b553b86b64f76081825127b935ae5088ab31ad629625ead09b05de2f52a9ccfff0a0a205c62555378ad238822b1c64d0326158aa99c17308d254caa9ad09b101d54ce04894b8aa632a749128620a97352e41fa552f947e54b654c87f714194e8e15b87990ec507ce0ba81f298df0acc1f941f3a74631ba088c11103e607126eac353147d1aae5358dd50d5554ae2d8853e95e70c4c3b447b9a0062bcc3dc55298dea1bcc11a823d09da5362a93c6cd0ead2ef65de8820aa4b004c008800f010e006c9cc89349f431c8464343e78bb2143c7d083e6aa47346c57384e3011d548614e831caa3f3ca455c551d953229ec7ff8a268d571aac55c551b8bba204c1a392a29a970af46a55519a1360fb2a84c1732a1109161778244aa2f0b9422483f2aa2b469421885610f3a4532a89c2b7200e1d9aa88c41f06fd543ea8686f30b0a01d288bc353222d543637c82ef0de55176a2e817326e64e5c045545d8122024ca2e550b847a0e0aa84cfeb2545541e07a8382aa0b25bc4d789eb161d540e4b589ab13ce2c3a8add15b14a55406535948d988e29a21a5d48d07e50c3e40a880b061e0d2aa7fc775148153f648885d2a41b2084611920d0eea28faa7dc247041e0a522c3c5470a8a161c2f44fa394a62a245338a0b147a0fe47d154f9917a08927b1c76d16962d5c1508f63103953de5308c49146d53d65338ab3156e2ac49cc8a3c9e1f3c3c32654f3a492290a624c399189136de32f8b1b0f5e36da224c2f1089153c66de940ca9df17b49cd54ed8c9a05b433c54eb84a21c8438450dfa8d651a48dc4cbf997e0e32418ca6b1062437a959c721256553a61af8868a9cf038c08780c4a8d72614008923528d55396a06824105da4342a71cb2700e935363d38d4ca9c301bc11e8b4ea9b3400c03a816d125d535e2f08542a9ab49544fd54d3a00642a41bf823d01d601d2a68c6fb003a1bd2034c71f00d1390672086a10b36428685087cea99b103c3e48e8b15d61f9c3f287870f0a11e43508b0d1f1a3bfa78fcf1f1121531e6458a14a9873cd458654b99fd60b0aa58c453064e11faa57c5cf295d058e4588162a95f3d143f854ad8a124fc2a54c8771866011c10d8274a92f2c1c4749374a9131dac3b78ab1130a0b1c8f18fd6a90b114c4e04ea18f0a3a82a41c1d30d4551d638a8b02a80f501c5865473864e1fba8f1c46928d52c668f1946b1b4226164c28175163151ae0b9939728d1478e233923508d2004c8f1546981221a64a2e8c16a8cf119c2348086a8bb15a413b49858fba0af44c285690ed1516e38a86c50e0e513428594c911d151462339450a89b1c543628bdb0e0e3a8c28484d8a88b484c1b8533d86a631da848c10b26793c763628c589adb322c4fe422f845e2a7c52d8f1d180e42443668ac31ada2b1c5658a91288a19eca25c0cd19e551261e09160a88b26dc4f989770da21b3c2f68623253b04245838f7aa1971d048b04d6d90a61f4494e94df1ada4b2a78ec35b157a1b1478e422f888e291486586c50d9a2af4561822f277f1e6c9df92e926b90c2e14d82970616098299cc647163620b499c48079096201aa21c1d703aa036aa17c61d0e1950862cb8f88a56b4ad455053c7a4aa286a968cb3f16113b6649e8c690aa9111e9e386c5088e2af41b28c07237535b63ee885306821e4c76c8d6c888f4f1c3668ac30d8a2af42238923282e4b4456554178f364ca458d53ff9d5a41ec310825713814ff678b8c76a7f31e6c67d80a30ec5349e4098d2710194fd6007801327e927263e089c8a5d71e6c97553f7801e004c0088932a7eb00444c34e4b873230ec1b982191c954fb63e08a8ca7d71e4c91649b987f226e29f3cec12989)))) (q (q (q (ReplayFast.packedGroup 6 0x2cee3fa8659289e1fd46b287f50cb2019c59d89330f7e29c4523897b154229741aa8f7f089a39ca59dc7f50cb2217c633806710923c5c568844b1706513c6b28d8e8feb019c8b580730fea1184210941e8feb019c32c833912661fd43df87db28d6478ca348013001e021c1a9802f27ee3f5c4c691b91b7e3dfca568cf90d0645123fac06718ce45ac32c885f00de50a44248449200e0bac177846922e20ae43a2954500c60a54360433980ce1f7432c87f508c645ac994879f0ed62b3c19c882115050ce632c882106711fd603387dd18ce261432c82f510be513c4248933245a1dac4c68fbd16761fd48708f1f21ca254c4c98a6714c63dec7ffc68511193c7e529894f131e293c52485cf0a0a1a1472983a510763c7a59dc9331bce43944a9899314c629b47bf8d411ef61f1c59d4fbd80ce319c4c2865910be1f74424844b289e25ec52e835b1b1f39ccaac433995424d8c28284c522d60c6c19c82b1157e363c18e4fb194fe28d452593e1208a2d7c3b5877f041e1bd453d4e739266263453889bb156e2a849b192a70d0613149f1914509922afa633cc670d221a5c73989231f622b1c07b950a9f6339cc5408691156a19ec5a044dd8a3e3dc482288850efe23b426e4e9b8d9e3ec2739c0671ce63a6a76fc84f1c793a6e34c86970cf624cc4c68e9b279e003c9fb801123723dfc473801b0a0a35046128f530f8e51da74dc67b0d22019c32c95590fba45ac323882105621dac3b24de794a62d0452c4d97aae21c8c39287931fca28726c7c2471761319e03386970d22319c3e880f70cb645ac32b86471ad2179c68ac765196b0b7c4074b318fba2cc2633c6910cf61964633944f2ab24d2c5a0938898cf1a4434c86970cf6019c4c2946b279e3f5c00793f71682006a58fc7230a0a35047a98c250a3e3df405c810b102e166c87640678c9e019a499c71d0e4629fa492cb9514d520ee282810318963f1c6b08817103617e43e3870d165a1bae22a8b3c87e308f43d486f680cf019c56186cd15022a7c91e80f70dd6214c1f8916b0cae0d1c98e82ef170e3ffc51643f187e2019c32c923d0dd646ec400c8530a4e118442487d728751bae0338659247a03dc5658ac322d64b8462394e11579019e37586571002196403383f1019a45ac32d883b10a60d1c98e876b0f6a0bbc93e89250f7e208476f492590a6204c69394df0b52388241dd23b10421dac997923290031bac1f88067019a196440089051075242e1a28237053524168b594e1091520ee32c806715062b1436687231542141452e8ab713ee25ec4928bda90034e2c91d46eb8cb2019c1f880cd0cae45ac37587b910a60d1c78b880119764c72400c85313ee2a845418ac5148e141439186cd163e349c40e85930bee242c38647b99aca25ec4fb8ab715422a0c5628a71148e297436687230a0a2ce438687cd1f791bae32c806704f648ea033c6590cae45ac1f8806708c2108440086eb0f72361c1f6861505c22e1c3a586f71f2654746f3923a8dd70fc48b5865700ce200432c846126e61baa400c46101ee214c1a388490fae179c8c788148dd710841e894f5247647cc375950d09d224cc1198d8e8dd70e7c6df835308da0b24389874b06861baca50838d10022ac47378b970d520f1c6cb4801806620946178a7f15662a7469582590216186c84746eb931a36fc37589af153629f45588ac11ae635f467c46eb904a30bc4108417136629fc5598a9d0ef62ce46b9880080cf195c8b5865b18ce183c30a80672006361caa6928706fe11a40dd823703e20144952406798ce196432b916b07e21bac07b883b08961e3c5a384e92ae6019c482893182ea07cc65a864d0b52203c16f82e921a1019e5508a71148e25f43fb8c4902ea285407d8066907703dc1f893730f1e2d1c274957312611bae32c86010dd6112c23384691d351bae32c926910be319c8b583f126e621243df91ad0dd613a490391f312662bac119883a98cf196432b916b1a2a03dc863846708d248348018c67168e4d3c37b4c679f260b24a8f957118ce311caa78a6898cf3e4c54d8a7d1572141463392e71a5d553e4128c471042104c54c8a7b155e36843bd91631672164c3e69502aa3f2a845418abf0a0a3ff46978a2f25cf091c1a29325046e0a541e2804ea41b03dc90650c781ee48348018d8707da03bc15782e105be0acc02790c7195d4836a86878fa35a1e3c90695008f1f3e4c4bd89f715422a0c5628a71148e2afc3e58ead0a0a0d4c3c78d2ea35b3b7c9738a9b2a3e29f276fcaa115062b14ab88b389a2b45ac32c86570c02217c93495750896119c2348e9b29ea46b468a876b1dbd53d69198edf9042481a74dd26915a2553c01a94f5240e47cca15840f1dbe0d4c624952504b20dcc6d48187039e02b42c98e9aaaeb0fc442493732aea400c1f682af056616e43ef5575a40e308c8f9555794e2291c52e844d2aad55ce11986f4aae31c5c3918a7a9b8300446e08086aab74694883554fa0f647ca730c33b2a9d144e0e78f4487e31a4434b86570bce45ac28986590d3203dc73092cb15961f64a85833b07e229bc4078a5b07fe2eea730c51301ee1a4434b916b0d3219ec7308853068e542c69391b927ee1efc3918f7e9cc3144c07b86910d2e195c2f3916b0592196c32c867b2ab60bd43ec833b07e2203c3da8e60aadf) (ReplayFast.packedGroup 6 0x119c2dd46c18cb249140e987f5006213bc8b58fb90c2e1b04119817501ca193466385b10a7e15043a0804c8d8300c43fa84ef1f72185c0638f7f0d821dac899839f06a63d3a360c1d303e63ee43fa803109de3dfc32b916b227a265c3a086c110560fdc1f682b9055e3ef600991789f73074c3fa803109de19648b58c1704663ee43b58bb90df61d044d482ed0d820fb260bc0310c5a005460b4233812a00c42778ae72a1a08cc15991fe9f731fd44108f7f8cb245ac01884ef158a2b2436687c11ce627145174e738e8254323fac7f51ce5265e23481731fd51fd632c80c90a6f13144cb40c98a6e2b3c32c92330062145c300882124662b14564897b13ee26ec55b8abf148e28543e0839f23be1fb462a82590b8e17349c284ad09b223a447987f5111a14342fc80c9129914de01886590c5a3dfc29b4fb190920fb4210885e9eff196494a4537959e2b2456287c1246614dc2df87ec8a6f3e4c919956d0a6e4e1213dd1450f8252b20e9c03103a613bc13d8ac3158e45aca86874124aa28b27b2c659238d1cce0eb83a30e6509ee01881d309de45ac32c827b1eca08f4a8686fb0e821dac4108fb09ecb192432b916b00625534aaa8427069618447bf427ba2d619640e98f65006213bca86874104f63ec67a88ac49eff1a6434b93cf002245e27b2cf6508c243027b2c6590d321a5c8e08c912a4a3c227a8caa1145e29743668dc29e3f3fb41f74cbd8cb22b2c5678cbc83a7074c739cabd158619646238aca9bcf400c15c459d8b3a16da0e9c6990d2e19640e993cf2589265e919921483a7196491981d3098a48520e9c65905ea265c919916b059219ec0188adf159e20849a68ac523fa2b244bd8ab7142a47943e08b090d4632d464c87ef03a6099458549978cb21a5c34c80311bce265c0074de78cb21a6434b8de7279e0044730cda120d632426f3c6590062265e8e085170c022b3c919882114ba291c1aa89969b1f1b1ca9f8e30996b15e43504c67958a1b1c55f4bf18d422ada4cbcf93103a2b145648ab7154213dc2fc85cd132d2cee347952c963f290c3948a3e932f48dc012881d09621364474827b0feb47f44dd8abf238a291a2e5cf93159e48da2e4c7470ac701342a144f795922afc3e08f9687671f0458487ef05a2448a018c64f0061019e37a880f0612028a018c03100ce319c1d9901915961f442b180cd0b9213dc96d45c98062019c63383b30fa2158c066865b22d6195c6b48c271cc24b2a2e2c4630fba21221d9c0310ac6296c63380cd00ce171432d916b0cb2401c56586f5041e08f411c8a45076628b22e2c031157a2b1c32c90ac8ac700c403389852a8e1964288d1e3259500c6327803082d73d4480386f102d63ee227bc0930cb645ac32b8d691d6a179c40782df05d20b9c5828cb30115137675a80950ace158c047876501d2028c96b403180ce00c43e880f709ba024c32d916b0cae35a42f38cb50ec513760338031184e00c426e80f700ce40643e8865b22d6195c6b48eb509ee179c7b38853101513de994806689bb019c269c7d1274645aa19cc23d1d4d00c649984d300ce319c26e80cd067214442e587f5033e2634018895714fe265c53a8a7914962e547bd835b14be330c53d806d14060f0c88390a52a2901b608183ab1f924482018c74d0c7201b401884c5269e1be2018c6d7131a00c454e8973156629649028f750a3e17244128821080e420a018c98d09ee17140188bc10b9e3dec28f85050a0622343e484570fda4bf448ac76b1fc917164c68967152e3d9458f85990d1624547bd44f794a633f4527406d931a2cec54e89b312e62acc52c920515762ec4362835b09ee094412b881d0b8a3fcc56e806c96772cec5ba80311782173c7bd8bf115321dfc3f690290f8e22325f8c0310a0a2d04341888d0f9209643874b7599862aba59dc36514a6263c5278de71b8a29542828683104e40a45ab8bb111220b4446091228feb03348dc93f7001e00447eb80130a0a006c2e789330a3e13148b588212a1a324a2e5c06718ce137406686590a220ce4648897b13ee26ec55b8a8315422b24499819f0b9e14146c793630a461efc3e387c9098a2244446887b22d60c6c35482c9157e1b142e58ffd1866074c02244dd89a60ce4033916b00e6109c32c941f297611a4499954728d6004c00d806722d6109c039941f08d21184aa38087074a4fdca5d80130cb251ac4738c91131a46e441d907f01de0e0c107934f13b22c62269cb3b08da1fd432c8c67019a0ce428884d30f7e2dd44998d8f1f6224cc0cf87bf019a180431c8e7312662634a23932b1eea173c7b88bc10fda3dec3bf8785122a2c3445a84dd0b9e1fb43b58bf10dea1414281820f14721a345af86a7076e076226eca99147e1414a5684dc9ce71efc5298a4f14b2141479485cf0a3e42e452a4d8f956e2a0c5508ac90a0a3ca42e78bf1157d2dd63df80cd27ee003c0088fd7002632448dc8933003614142e787ed17e2324a269c7f5167619640338d8f28e224cc2698cd7148628e451e85cf0a0a147c262831b1b8d134e499898d08da294c4a78a4f14b228c428285cf0a3e13148b5831b059220945ba8dc514aa105c13188272052134c5854d8f926626344bd8ab715062a845648a5d26c61414262831b16822afc34186c509ee2ec2288cc6700ce159c2b186570a21)) (q (ReplayFast.packedGroup 6 0xc741cd846316a931064c28fb88737131418d8acf098a1b1464e839b009642da398c73114552cc678b8390873745b4372839b260e087c3bf8a42879b2aec4b589ab155e28fc5068abf153254b46bd8f7a873728bc3bf8a2a8467296452e92b914a9074e044869700da1a64598800e80db0224aa3803101ca13bc27084c5011219640e991e301160c6c03680890062039427081d3011619648f1823307350c6e5638abd15961dfc18d406da2d60b240cf84ef159e13141e687bf006b310401a806c98833c5c87e8d73157625ac4f389ab1ec90e6e06684ef159e13ac262862d0cb6161c03a804b07360f343df8b3b9f7a1b1493d86e5043e3a149838dc714550f366208eb483a7324c32c803101ca13bc27584e1098a02240e9938d0022462c3ee8cbd0ec62c5403a81ef0ed60bac177820d06362cec6678065079a127a649c03101ca13ac32d80750c5a13bc32c823309c2131404481d3019a37120e9c98528d62c640e992ca967745b459d8a3e8b931a6434b8b31002108ce04480e5098a00c427784e10cb208cc34c869719261f7404693190ed6172418d4dc58b0e00e4025801107364ca4620c76b0b9345b451f8a55208a2afa18dcac71a1e2af2119c6990d2e2614a358b191246074e9638c9081cb022401881d322d6195c32c80e515be08cc00b80e906360334a868473136a17243ed84dc8b9317a428a85c8936b03a411b891d19660fdc41294990feb558452e4473a136459218dc9852a8e417a119c03101ca2b7c04481d30cb2195c8b58233019a3364a8685e906361fd40cf84730f7e310429f86111369310656784fb1882559a4dad50d136a150c2e4808b046e0ad41c08279041931065ac870f0e0e00d441088190d8a371455d896b13ce3bbc5574b5997662afa239d16b0cb6514c045851504620ad429f8b1518810c6e04895370a2a39842e442338cb2195c04489852a8e51ac8f1831b0466004c6d092cb19221844362801b16b2083c94340e583a60394044865922d611cc7dc80cd2a1a00c404481d308e6005c4d8865901ca3ee40668ea71fda3fc2753c6111e4a19342b38cc71d4d3fb604481d3159e00c423989b10cb203947dc916b05921efc3ed8fed001e00dc0cf90649fe302240e9803108e626c432c80e51f7245ac16490b9033e05c48dd8fb1959e02ac7d8906b006a112c036884910be031423680fb1fe24cac6e389cb1af93fc63828ac912f627dc55087c71fe142e60448153001d41ae78b906b2656371c5188a4f0fee27fa835caa1142a291c1db8b2c9f73551c8f1800e936318b4a9e447383a645ac4d88473019a543404481d3136211cc66c80e50cb245ac1648acf0fea067c7dc87bf1fda00dc832d1bb00db3c5c8359447265620946e38b93129e28c452789ff14aa01b420b9064a0d73c5c564897b13ee2adc55f8a5d15422854523806d1d460edca654fed959e1c1c3628fbd957629546e38abe9f7319640e980e508e6022466c87f50cae17a48b5803128a6145404585c9056a08ac106824723763ec66b9932b1b8e28c452789ff297a4eea6b9caa1142a291c1db93ba8feb00443fa44738112074c072916b05921964aa3946b23c60adc83f9469259632447eb801323720edc1a988e7005e006c48181030e3a366c596910d1f92112c6b982511f6201b46ff87bf11a21fc423983309363074c07280890cb2195c8b580310c5a185c18d80cd227a26c466cc0930ace38824d8cacf019a031c2f490b70a7e012c27d85150ad226c43df839b1e2e1c1c66c8f8314aa2afc202933486370224018954728d6478c7de40e58112195c8b58031012a02444c287dd0bd2033418d80e51f72005c4d881130a2a192caa5853e9f73022404a8091130a039406682b10fba00c4a9b808d2632145417782eb0b924e9412d84631eff0f2c14940e5819a00c431686170a7e0394a9b85149ecb2abc52a8eef941a2a640368f7a9d4f145429f41d3811200c434b86990cb2074c8b586570c8e17a47538f6515be3dfc9e78011001e00fc7774f7f96620222753d16b0cb60c6c8038ea70fba49fa7b2c65903a602245988c929ea3494c5688a4499271a6434b8c9122963c2464990449ddf1a6434b808900621724730806300223244aa293b31ddd398604682b127a935ee22c806c997b01c40378db30f7a15a49984ae78e82465229bc39f075627f20e9c6590d321a5c044898528d64f3c648800f0036196c8b586472a2603266618b188113193c01880c9158e022426284ef157a3e4c65e408981922b0c04481d30cb22b2c5739076819300c406484ef0cb214da064c08903a62b9c06445cbaa1a45aa064c0890cb200c40648adf2466195c4108ac514ba47f47a89563041e2e1a064c0891eca022432c8031019213bc26285ca819302240e980c915cf45ac066950c8193022432c80c9238d16c62d884c11e1d1b061e38d7a86a301c42ae808b02ed02260e986c101124904119c03109de45ac32b823d084e265c2dd8233250e0ae4009861122f10a2611a86fa81131b047c98031011213842758659246645ac30a954d250e2b3c0ba820f04621b8c49440898d8200c456f86590f6645ac32b899701122b9c0ba95548113109c2dd82b3046200441f682f321524a1c230835105121844145808895cf1b048b584270b76265c32c803115ce1fd60098e608b77) (ReplayFast.packedGroup 6 0x511c3b583f7102a24dc252414192f627dc55f8aa10e2e477c12c8257103a17e44e08b58825b00d4429803129be196c8b58657068e2fec3cb40c3806a03dc8b5950d01850446ab587968187030c03680f38cb206e2061d16b006a03dca8680310cae196c0368089003a00d407b86590186024c921812d0cb201b400e8515098219340a8848b2aad030e018862d006a1e5c06189b11c4101b6044801d006200d407b80f300da214c230831d10921f5c32d916b068e10844cb84a505721284009954503de00fc0a0854481e700d401880f7168e2ee2036c089003a00d407b865900da196c18e80f30fae04440bb40f3806200d407b801d063a01b432b80890cb20a6c079431d806a19640188c17063903ce1e5916b0cb603dc0bb85db079a0e6c07943cd809a150c287803f05660396072955307ee4d441f6844b0a650e6e2ed83451c52203c298844905ca4ef42de406d803a00c401a80f70c5a195c18e829b00d90c760f9817501861932036c035006203dc044865b0cb201b214dc17308d2427a036c62d03e205dc2ed8549009601b41e480c7022a0522036cb4900da4b64523930716ba28ba0bbc0131b81030e2ed952a811300d432c801d006203dc04a80910a4e196c8b5808902ee005c0618f0f245208cc0dc87b50dee08e48db423383e218b411941778112196c048801d006a03dc710950f006200d407b8091003a0224710865b02ee16c42938659248604b40dcd49909161fd2096c62d1f81022601a916b0676196c00e85270fb200c407b865908ce0abc18e82472a1a16ec1fb909b09f2203c04483cb2a9214f414d9553169102263168617018e2d24044804b0a8a01b427d8d2e81cb54d41cd401d803a039407480350d2e1a6400787d901ee45ac19d8473106e2032072c0e5006a1a5c34c801d001e1f6407b865b22d6192430a833b0372214c231880d2136129425080c5025a37d20dcc0350cb2007434b8699001e47048b5833b0fb219ec07b8837102616fc0dc427980960a52072c01d006a00c4072873d04f203a48b584730b9109e6018801d01ca00d439e86970d32003c3ec867b0cb2196c8b591c10f6a0cec407880d0b7e214c0dccd6517e1039601a86970d32007400787d90062196c8b5833b01ca214c23180f7101a426c25289b11be9039634b8699003a003c8e0867b0cb200c44d893d2803b1a6434b865900620f3426284ef04f200c41e684eb09c213bc07286990d2e19ec01a86590fb202346f386150cb645ac19d823108e649c400e880f0372376c29a903727a50f3607286990d2e00d40188ef7079a4f3c008803f2a8a24d407b85430bc201d41f885868b9308f437b45878d2e1a6432c8c91188e36821e6cef7006a00c41e684dd8f6a338a1e6c0e51dee1a640188adf03de19ec01a865922d60cec8e093d310a6118c21884a483a71ccc50940e58d321a5c32c803101ca131427781d304f3248c12ecc911ca2495a0e9c03101ca138427780350cb21f64046865b22d6192430a833b055a09740e9885308c64eb407b8f93101a1dac13c839b948a2af418dccab145909e6410956c83a706e40e983cb248608ae19d874304b608ac149425d88ce4f2a0e9c62d1bb6052481b804b0791039634c86970cf600d432c803101ca248c9e78fd71922004449a803f2a8a074c6d0873d041b39a42a141d38022551401f8f090d8e1dd481689190e86150c2df882307ee4bdc20786a7010e071c42983491859039601a803101ca1cf42e540e5806a1f6432d916b067603dc072885308c6203484d84a1094a37d40a081350c2d0396018803501ee45ac32c91c123f20cec3ec9243041a0f2c0e9824701ca122c22592be846737741e48148841b18b4a1992430096151427d8d2f048e0a544ca88450639074e2458d7281cb0a4c4ca831c81134e7c0368c472aa101b66ea8dfc806b193c044803101ca13bc275803500da074c32c8c41019a0834119825d012605c48b594e70c1e161c4da804c84bb003c3ed84dd22d508ce01880e509de13ac01a81d3011219641cd820d84661ef20e9c03101ca13bc01a84eb09c20224aa3865903a609e43df825d23c6022c8b582b5046208349018247170e44446b5831b14b62af4565903b14dd0c6e8ef949a84bb039401a81d3006213bc04486592a8e131412e427981ca00d403681d3011200c427086592a8e13bc262825d23c6022c8b580cd00de0ad41188b1506fa0e0c10692030c2609e42c3425da31a4b2a0e9c0890062138427586592a8e13bc04887dd011a4c645ea87bc80db00d404486970d3201b4074800f0fba074a119c2f105de32ca0e9d16b0c8e11cc702406d8d321a5c01a803101ca138427784c5011201b40e9931f1245074e044803101ca13842e4808c80db20dc8a04035846603940e984c5006213bc32c808900da310418d80cd159e09743df87db001e067c8b582c90c1e161c59d804b00690976119865901ca01b412e83cd217245aa1e6c0e5098a00c427781d3011201b4620831b033e05c48b582c90c2a3ec212ec03109d6196c03a803109d613bc04481531b66003c3258ba084670394262803109de1964044806d18820c6c78b825d04660e6c3b5916d13ce0f321cdd32922d5097601880e509de02243ee84eb0cb2074c04a85e900da310406680150c5a196c85b807500960ac4994825d05d6))) (q (q (ReplayFast.packedGroup 6 0x2b1c00e8a910cf62a7c74085ed05ea18e431080f3273208ce12e8aca82ef142428585ed07323f7c12b8ead11d227049ba8ebc81e72b1c55e876d0f8227cc4bb89a713aa31a400180611112241c46782a701e502260448ac114860d4c00e92251a55022631c801d0cf6022428b80f904660a6c0bb895f13b6267c54b8a9b149e28e453186cd07620fe48c48cd70be617c45508e8126d21a843a085cd1dd6344a0bbc71d0466007414d85ed0cf62e8c7a18f8d269a05dc5358a57055b142c284914682ef19ec0bb429b95122a145308a3715ae21ac52642338e3a007433d934d046628dc520894b19d228e4a568f7d1736142c4b84233803a19ec31c80890a2e03e417a8233151a2a6c5358f350762097454685ed156226bc4b78ac50d42458ca668c5d1bfd08ce00e867b0c72022428b80f90466298c9cc825d154108ce119867b02eb323c7a18ba3269a05d212ec837108d08ce00e846714c24e6401d8a9284572cfc31141f18fde1d5c0dcc31f2a4103e617a8acf028203e47df8a5881f34d347c980f9146e29044c5894b147a33a49248a33146228fc51c90150e123a8ca568e81065a442ca4840f9a69a3e4c07c8a8d12de26bc54d8a6b1572295c7738f3507620fe41aa895d06e503e69a68f9301f206e454c924d14a906e663f8c550372267c5278a6324260d541d88e82837317b47c68c8f1dea04244b04141a69a3e4c17a8107151e26cc4b99225153a2b045368a4315763cd470f8b6f13aa53246194107a69a3e4c0a08a371482262c4a58a3d19d249245198a3f147240543848ea3295a3df4740850b191e0cb47a2910b1866041c5834141a69a0504546896f135e2a6c55c8f350bda3d0c6478b030a16387c2848c332a0a041c7e98b0682834d3407c814112d62a647a18177991e05d6584850b296d05063b68c5513aa31a484384cf025a2a5c8518a6319723e5c74085c7186623cc286412d98fe08643b6908718d2275462a83d10bda3e347a18c8f24263cd44b08c33020e224c47e8ec5054e1f0c07941118bda31542678c691bb22dbc76c8f9715ee174207cc99b15122a145308a8b18aa1f04a2d4089803a19ec044822f05763efc9d8803116821b348a140f38eb216746f0408988ce19ec00e803b23e249ac91e8353247634c42f68d2b276100ee58d8649168500d65428a8f203e29ca018ca8914f2329454b401d8c9e00d400e87d101ee196c8b58d690062214c0794031a2d600d400e87d10cb635a475a94530112196407c803b0062022c2228763014632ca018c03b006200d400e87d101ee45ac32d8d69025a022432c9358807703e40188035003a1f4407b916b0cb635a40968eb528a6022432b865923c63ee401d9545007e1854308854481f345ac01a801d0fa2196c6b48eb528a6022407b86570cb203e4088808b24621d8c13080a305be2e841e58293236d044600e808901f20442096c5db0ace3452088c0350cb2309c96a40f989a600d2044c035003a195c32d808881e70d1c40640899ad24d7a036c4a5026a128200ec0350cb200c407b801d00da0224293885301f213bc27084eb01e646940bb864d0cb645ac1a38bfb02224db494484a481f3007401a808910a6149c036803101ee3bdc56f916b0cae0d1c2188bfb028204b43cb87bf08ca129425081c703660f04a86864d009a3e4c2d885430b7e03e48588db50d5228946e18a52828310c423089971bbe1292044c06d0cb645ac32b80310112138430a803b0cb213bc0dc801d00da196c8b58657006202242708615007600d432c80f702824c843ec87d70c9a4db46688905254d0506036916b0062022430a803501ee05042ed8473226e203a0a0c01d00da196c8b58657006202242708615007600d407b8f0f028202440b881b3011633441189317058a0e0a0a0c4e11666185432b916b0cb607c43cb903708e60cec29a880e807700c480192872a9a265c1bf8237046205d40f883cf007200ec81b4089a2d6196c036803501ee02243da85c881131964044803100da2b7c0dc4089806201b456f865722d6007401a80f70cb2400c4cb85bb063a08ac04487d7028108ae5a385c88283400c2dd80890bb60504943847305ce203a0a0c0c70c2215240269325068a0e5c407876b10424af2044cde7002632446d08c47126901b600e8031006a03dc32c806d09de13ac044852710a603cc0bb864d0cb645ac1a38bfb2606067c75c94df0f7e05020bbc8532642223c2ed8bfb10160d1c3dd40f3806a214c293803109de131432c880108c221249a287d70c9a05cc12e40e5809640da044c089006201b427780f300da183c32d80890c2a00c427084ef003a00d407b86592486012c07280930bb608cc6e5854681cb3c3c5998233036640da044c03100da1384277801d006a196404493210fb21f5c32681f302e63702044c03100da13ac27784c5006a196400e80f70cb645ac30a829b06d608cc072844b01124b82072c3cb006213ac14d916b09c213bc01a80f70cb24dcc7f5864b045605dc2ed808f0b7a0acc2948e2901c908ae1e5808d04560ab4072436b806a19640dd81152a2e24c2061d373022902267c98ad12a5e498438b8de50dca29048a4836b172d01b600e803501ee1964044806d0186214c09687bf0fae196c8b58657068e1e5c232950d033e03dc0a0cf9323f23c5c0a08821104a) (ReplayFast.packedGroup 6 0x2ac46318c8f1e861a8c08c850b034647420bac71d02e90f8e5d185ed0d9a0a6a19fc031003a301c7c9803b06d600c433d82f5042e301c5678c8f269a3d0c2f68f8d17463e4c19f8ab115722dbc70f839b10ce318a19fc031180e3e4c567829a8077118c01d421788da00745448a8d151e2b5c0448c07185e2a4a044c7c115161db463f8c550fde2c24a2682d104ca441419840318112007407b8031042e08bc1f194dd003a2a145278a63100e28e478b83f9089a27749678a071a26012c61b907b067e53ea1f1c01d042e19ec31c83e307e20f34647934d0b6229ac52b8b95158916c62858ba3006e0bd43668e67279232143518825196a14f469e8c630a8b068c08c896c8a7b3a048b1888d082230ca1f8c95b13ae266c5448a8d244629845268a9307fe34f4872877d0ef630cc29a881d0c420d8c1b083f08a6b22ac40d85f915ba0a9475543e3803a085c117808901ee1f6417a867b1096201c19d85ed07c625bc4f58a6b14ae2904647844d02124ffa1f1c01d0cf602243ec80f7042e08bc4258807067617b401885170fc24d3436685350a8a0f8c29e4545949238c4519453d9e86142428585ed1f1a2e8c17a853d228e28c229ece810d9a38c42a28a5486771f844ad899b15122a349118a61149a28dc1aa881d06762a2c1f1ce691ced0cee1aa83b107f20dcc61b87171c1227546c78bd911a20cea10bc031011203dc3858217158629bc5658c23148a14f483b421781121c2c01880f7042e2a6c5318aa1184628e429e8c471531085e00e80890e1600c428b80f70fc219ec1f1853d0b0e17b47c982f517463d0c6478f8d269a085c285859d156229ac55c8e810e2e5024805943c8b3b311c5348aaf10fa32144129163196a1044a8142179f260bd45628a71156e2afc740871718d21c5c285810902162b8c4e08b0d0ef2085a2c3ca8d1526311c545453d8d321a5c6a694e11bce53621f1c01d0cf602243f0870b07c617b4018851705ea2e8c7a18c8f1f1a4d3429e8c850d421a8c65a85970ba6068c57a45458e2e31a44ea8061161a2444a1b453d8bda2ac451e8a67156e14245758d2b1b361df43bd835906ae2bfa1f1c95b13ae266c5448a8d2446298451b8a93081e0ec4411877d0ef634f443988891866227c46c83e3103a18841ac835707e3142458343e3903617e456e837106e6084406e833b83ae4472018c0890676201c01894dd0c72007433d80890676201c018822f07c617b41f845338e4629e21f8cc25289d0f8e4ad89d715122a145468a61149a29cc54983ff0e4635042828f7d1a7a208c9aa87510efa206c1f18fa71ee500c6044833b100e0bd433d803112be267c54b8a6314ea2a8441286a30822073c847403187e20cec1e8801d0112201c1b287e10cf617b45d193b100623d0c988934d190a34f441288210d42318c65a8e270efa50848bb43f1803a19ec1f8433b803a14cc117833b0f7114d6a3e881c867714cc04480f70fb21a5c4258d27067e4c6c19d45338e16489c0448533003a1c2c33d83f101ee19ec2f68cf3262114ce3858b490e161e3a1f8ca9112b6275c5428a8d2446298453987230a0a3df43868c251ea61f2c1e543cd9e8653721e4ca8d15163184549433b803a0cec1e68f1707920fc43558533157a28fc5349267141914ce3638e2f18ee26e451c45319916284a1f8c051003a18c434c9542879b296c52b8a5514963a143638c7a867729845268a8b146e382450f4089803a02241178ac715860cec41b884725c50cee00e8ac3045e119c55e8c4700762b2a044c08906760f3454d8a9d07e2144a294ca750e3a267c4ed895f1b6a360411d84f90e823b4c3024513985e2a8212ece810b9e39ec034850304b913e62f88e8f1daa23d427c91290a1913e62e78e7b05aa30ca1e6c33b0112007417a867b079a1c4c56b871d12661c94515823b12e627bc2f686231e86322c0858109142227041e2804b03ea0c2a1e6c08906761b5c1b2801d05ea19ec1e68a8d135e27ac5588a6b0bda188c7a18c251d02142c27c43cd86761b5c0448365003a0bd433d83cd151e27bc4d98ab3244a29b43668b6f0c463d0c6128e8109f31424224cc8b02160424571889511d6036c3048cb509b50f3636683cd0cf64d3422444d38a121f042f68f8d174620741b18361160e270444c88e90202036c9ba860888933d0c2f6862317460a6a222c29b0c450f3600e867b0f823df4285850907990fc641b9218879b275c4ad8b09045629844eb895b079717e440d83a50dd6479a19dc01d0cf62b3c9a6833b12be2a1454b8a9b153a428c5318a9923ea27247408cb91f2e3a8c3b684cf0b8e1fbc286832d11ed0cee00e867b159e4d347c9808906ca0bd416285ed17463d0c6478f8d06762b045588a6b15723a045b78e1f073714240858109274e27043c18217842e1b8a19dcacf003a19ec0448365058a2e8c2f682bb0a2e4d347c9833b15662aec6238b6f18d2508c564436b86f2296219dcacf003a19ec0448365058a323c7a18ba30bda4d347c9829b96de0a6a18ecb6f25a10b165448a8d14c22a3c545876d18fe31543e08b09289a321c3f7910b11e20cb446242bba69a3e4c9da93b116f600d42f68f43191e2dbc902829b8a124b4212ec5130d4d08ceaae8a52811300740448ac3158e2ad45228a6f045e09749cc8acf003a08cc117425d87a2)) (q (ReplayFast.packedGroup 6 0x230c5c9861f295a17b47c68ba324aa36044e6891902ee28fa48ccc7f278a4dac11149059f262acc0888aae918b119c01888490f7b20bc3fa42bb9e6a42d20a0c2bb0a2e050210bc01d05ea2a44544821714c238ec6008c07151a2b5c0448a8e842f00c43de80cd042e1f643dcc84b0f720c34a20880c842f00743de8031019a2a2410b868315222314482801d149a4d7467d8e7d146d241600e8a8f15222b5c526899b13ae256c54687c111ef52b48a3475d8f8232e4a5686190eba2074152942c918b00745488ad70f7a293401880cd08da2a2410b868313ae0bd44cd8685112221ec4ad809515160cec3ee927726760e944d29263228e4c3c02284ab15fa1454539804b10ce2bcc435cf411091219e66391ce8f7b0bd400e8a910062261423392230f722b5c3de833a900310ac3fac5bb16351ef600e8985151a119c3dc8a8f0f822f745398709003a3da43ddc7411b6d0cee5468a8f0f822a4456b846d1512266c4eb8a8b058a1db4a2d916c842f007454882f50676298471d8c01042d0cee3dd801d15220bd423681750062033400e87d91096201c80c833a8f77007454882f50062261423387b90f76085c53047bb803a2a4401884670f722b5c5478985151a1f047be84670f722a3c4eb895b15222c24115c5090a160f2c11547b98fb2212c42447978bda387c3c7d04d0d311a5e34186850bda0e945d18f8d209a50ac4438ae3111a22c40b0869706b6381c1ed92630ea230ca1edc3fb08f20b2c1ed4751910e227c02f86071da2036c0fb8c368d3350ac7a28b0d07f611e234bca5914aa1ca470f8edb161a4dac3c186e28a7b0fec58640318d321a5c01893cf1fae46e433d8923041b00749fa8011001e00fc48188e7005e00e429e86ab003603dc106470b86ba32d4719420d8bda329430293f7098a0832355c5ed0e3a2d043028b5b196a318c6478f4319163bcc351810b0a16061c4b6839b04aa38ca29ec011001e00fc48188e7005e17b401c8607190a323c6528f431de63a043509163098a2d6c65a93f70a1616fc2a1871301ee006c1cd8e3309b6095473f439b8212142c284810b167a1c742f686c51c3e0e6c1f8c7c921f90cfe2f68c991846181c69e8c85104a3bcc35080db0af210447224031806226141f88e3b08c61f7417a867b0a7a2a5c5278aa10d560cfc54e46ab86b6267c4af8d3d10423dc435086a30ed637fc3b1845903420a741f2453d8a7a00c44c283f11c7619ec35586eb88da0bd432585458bda34f46318f43191e3e3435086a30b2e1512325c9f712f6192c52e44499e8614242f6871d16de323c1cd84488d5714f4018898505ea19ec4b389e314a6192e1ad86498bda20743688f432122323a29ec031130a00741f88e3b08da0bd433d895b13ae266c5448a851526293429e861187d62a3a29ec01d00620fc471d8a931512118c3ee867b067f214c1a080f7067d0fae1ad8d3d1ee23dec29e850b111a042c22c862307d60e5229ec6271a7e27421f8c01d07e219ec0188985045e184429e464790d2249a308c639003a19ec0188985045e0b3e3a682cf29ba0bd42f6861114ce273c4c98a4914e20d6c66b8e9b079a40d469e850b0a0a112431146118fc20bd42e583cd006e142c2848ba3269a451a2e5ca53131e272c1e6850b0a0a32148b186a110ea32d4a7e42cf950a29845498a4d07fe4cec1d2835b10fa0b3c1ee83df1c0e07fc77488cc8a7b0bd40ba83cd006e53749a685ed191e329428585090a7a299c5248a7106b6335c7ba9035089114f65d1934d228e2e8c5298a5914ba3a0464291630d4232d46ff853d1edd0fc6018901900621f741f88713159e36c43cd883717d5141e3cd92e919f50fc61f8801d0cf600c44c2934d05ea17242e5850714c6254c2f68c8f06b604240858f231381141e2e5801d0cf60bd40188985045e4d342e4850712e62a74980850b0a120e941ad91e68a0f00dc00e867b05ea00c44c2822f269a1724323895f152e3a041d2844d06b6381c1c793570e061c1412e861114ea0d6c1d2895f07f230ec1b98eb326d202b428387411531191e00e867b05ea00c44c2822f269a17245d18631806e0ab22e5c01d0cf60bd40188985045e4d342e495311e86257c4cf8a9714c60e94226835b134a381c1c78e8104ae172c308ca39267245022e5c35b089a0e941fc8c3b06e63acc81580ad1d8621843e387068b93485c4a78a4f0c42188c084810b13821b441ae8c7687e300c44c2801d045e0bd433d8175950a2a3c56b8a4d007729844cd89d712b64cec1d2835b1c0e0e3c12b8109021627047be86210f8e17dc8a340318062118c34b801d02ea08bc01d92450fb2214c1a080f71b3a20348c1918f274250e20bac03108c619ec0ba8a9707e230043ec8853068203dc550833f901a204c3b585bf067d0fc600e8175150a2a6c54b803108da0bd431c8a9d21461c742898b09180e2a648fa876d18fe3e5c26787ef2a4e099416685c711fe3b620bac01d0062118c17a867b02ea30043ec8853068203dc40688130ed616fc1f885c90d422ac22e4c5ed1746323c7a1934d21f634aa1f8ca8915260cfe41186a707ee39e20bac03108da0bd433d8217067e05d44d98ab315822b2436683f1159e1c9451585b18bda34ac6318825018e0fdc1b491dd15b10fc62f68d3d18c62dbc64785450d4505d62368175135e) (ReplayFast.packedGroup 6 0x27ac5589381158a2ae453584d509ae458c80588752a0a24440ea941a8b3b00c4293859d291a29c22cec5ed130a3e4c5b780310a4e0bd44ae859d10fa25c46238685104a2084208877b2a0525c66238aae92bb17b45b794131746119c018809101861f844c282f513ee2adc55f856118d221d4571888d122216c43de8a47120b2afc63489f7174617b43028c6309aa031c8d885d30d52071c0ea81d7186628549bc8a2f078a36123decc6913aa530a2d8cba3209230cc16d82d70dc50f8e3cb80f30062261431c87bd07c61c743928ac9158228ac48285b114d9241631c803101e6261423387970f7a0f8c38e872514562b24389846d1846217c52188491fca0c54a8c45458e3a2aca1f1c639006203cc4c284670f2e1ef436b82f5120a1fd41f18ac51582208441285450f0a1e1c82486850d0654121f1cba30bda0f441f189ef159234ac49bc82518c6208482483690ef645da1f1c5ed0d9a2dbc3e08bdd197252b41f147f5956e2acca448ab11bb21fd4a9383f72611241607989850f2e18e401884670f7a1b5c17a846d10be21243df831507da0fdc3fa890526f924c6462822a920b52b42f686cd16722dbc38383e3104a2b221f1c5ed1f1a2e4c46283e30c451fd655b8ab32912208a3dec2f51f262b3c08887bd08da1fd45628ac119862ae23fac7f51592234e6238aba8feb2e8c3e08b09185e050455f47bd88ce217c42487bf062a0fb41fb87bd259229c23dec2f50f7252b42f68b6f1f1a2e8c1d285611d1622444e68d2a8f732b14560906d157104460888ab28f2f03cc0188467130a007417a8a891526488c2c3821701ee149c530831d0e461c945398a1f1a9a427c0b68445969e08e403a431d93ae256c18e8a37088a20741ae835f0ac21e3e4e0875d8c4a1be61c4870c8ac31a1482a4445874a275c4ad85f726163da41e589890a163fcc502431d881e2bac7d48c88842f2a340f0cc2f151d050e2458c67279103ce01882170bda03e4079831d0286301ca0b8a49037b397c5354143863a00c407c80f3028629b452c8e3b0379050e00e82170bda0c74117803101f22b3c7c68ba3019a03cc17a8091012a18e4222874d0fba38ec5248a67139e29a4362925b1c3e0d6c5b78a5f03c204ec22592cf143615843428875120e15641c78397028646822acc6850d8a17b430f81090e1a156459e45618bda3e345d186aa83c30d6c4e78ba30bda28cc56893c515c63d1c0f04445803a08bc0188f930ac211145358463109e21248cb87bf138a0f0451444459f2617b400e822f1f1a2e8c17a86f916de1f045ee8cb916122e4ca568141118a111237ccc5914a515867c993fc863b00c407c80f3042e17b417a8639130a20041cd8a67139e264c4a98a6f14da29ac2b0871d0d9a1f045ee86d7063918c64628c8e8ac32b3c1c5439b884a1fd21c5cf930bda2e8c7c68b6f02220e2c4f58ab91482248c79a8623073618821c5c5ed1f1a2e8c3e08bdd161252b45c98141118a188c6ea92ed0716479a0a0cb9318fe1db463481f70fde099416883311616234c79a889b044504467c98aaf1562034c08840f98fb203dc3dc40f381e603e4a0b814109a729640decac10d9a00741bc4141803a085c079822f01f2050436b8031019a11b417a81bd09a615841078ee704763aa22b0c2171eda1be2269c5ed1f1a1c7436687c117ba462465c8b6f295a2e4c46286231d02134a0dec01d042e17b41178f8d17461c7436b82f5139606f452b85170d9a1f0418ecb6f295a231418e8622828300741178031019a294c0a0935d19f639f451e4141803a08bc559871d14a6278c4b38ab10c6232e207cc63905ea007410b80f3045e2b3c1568f1b0c720bd400e821701e608bc56780f9055a1d342f68f8d17460504342868310ea224448386970881050e0258bac827700744358cc7088615a42b085151ff2219c29f86330276050c1bf46978d0611348a380050d2d11065d185ed14aa1b1470f8441202e17261ae89cd13821566267855882830bd400e8217045e17b47c68ba3028111265d1878f15c50ab62f68f8d1746278c5298aaf0c621b14310802916de4eaa0a0c621055a172207cc01d01e63e4c1b58f93003a085c2f680f3045e2b3c7c6846d05ea18e45b7814113d62ac452b8ab91c3e496c07c84490d0a2b8c5d1846d224e11343cb444986ca27ac2f68f8d17460bd4740844881f317b45678f9316de3e345d182f5124603e20a0c2170bda0074079822f159e3e4c31c846d16de3e345d182f519721f045c981410f7a0d944828685010621d446189070eba295476e876d076524163e08b9319722c245d1822a8f7b2b3c3e08b931d9617b47c98b6f1f1a2e8c17a80f90d0a21d457189070eba29549e28a3082830074117863114a503ce10b82f50c7226140a08ab51586200452287bd158e27cc4db89770bda2b3c55e80f30d0a1a0c48240f387a217b43108acf1dea03ca493c9330e3a1c943dd8a2a82831ef40a048c58d0a21d447893751909211e79794ae8f7b1ef44234141842e119c4c2846d0bda007417a8639159e3e4c5d18f8d118a1efc18a90af02822dbc15d89238bda27ac5588ac1157229043428905a78a2b8a15dc46d15a23e4c5d185ed1f1a1c24a568bdb0e0e2dbc4828685124627bc55d8a431122273415d49238d0a11b456885ed1f1a2e4c0418ae31122)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b60e78455294206bc3514035865a1dcc3f7402d8e3a00b4215801d025a1b5c56a8baf028217b40198177006a273c3e086cd16720aea01ac42b15aa00745d7814102ee17b43e086cd16722dbc01a42c59eda404a0bbc5ed08561f844f18dd924e64d4c36694ad16de405c11d8b3d16d20df406383c5129a282a0a0c42b151229845848f6904760e6a096c02d06ca1f8400e82c500662e8c0968a690f822c2412c8140825b00741b287e1058a04b42c983a5174618e43f0811117ba00d63e08b93161252b465c85ed0ac249546c0825904562b8c01a88c4825b00745d185ed0c721f840888f93103e03cc4da87c119722c245b78da1172608ac1d28b451b0209640968eff006b226c48c402d805a1b5c01a85ed174600cc0838177139e1c745ee87c10d9a0aeea568b0916de096459f863082ef1c740168035020e00cc5d186d701e605dc2c987c117262f7465c94ad16120964498427b97262e8c3f787ed209e3d120bbcba30bda26d4008800f00263c24481835317ba1f043668cb9295a2c245b7825902ed041ea778a3c806b1f8400e8ad724aa00d43dd8a1e805b00743f08639159e0cec016838b132e29a2016c01d15a200cc31c87e102222ebc40f80f3005a164c13d87c11726041c6ea8a3f17ba32e4a568b0908a605de59f8176820f1f843b680d30fde0c9c15d810684f750ac0968dd504f504b6a15904d07a231fc63485cb1de201f4342812d1d6100b601689b582e611a432e909e805b17b46d08f090ac227543e08f3500590cee3f08acf14c22a2c19d89978f82211e12c90fc822304445444801841e09ba398c88d160e04244ac472b8d063d0a224c35b089a17b46838df70891172e63f8ef10e521db48438c69285617b4826802d161a1f146fb8ae28b472a5c63c8a52805b1db47cb802d0fdd00de2268a56806700dc0198029133d14a60eb8a0287d711a491a954087c7038c1e7439b96d20df406383c50e66281212ec25d158e1cc455d425d9bae3eb45164195832a2b1c55d872f14fd06561cd872b150105ae54084d5157903e65448ae9155d03ce0798a9f0062065407c816b0a4e03cca6e416b806209743ee80f9032a03cc0488095019a2a845278a9d19ae2e5451c8cc314c62a644108db10ed64c6499486f307c63514972807502d6044c936433792b6275c5498a4d151a29841ff835b074a21f4411877b0efa0f7c71a838e84bb00c40ca80f301f206f429394dc81f300c40ca80f904ba03cc5278e3b14c60e94226835b071a091c9678a2107d60cda27cc443198e219c861853e87d70c4c3ee865f22b10cde3ee833716350f8e048953701190f36529844d14cd0e6e3949568859f292c0698a5484bb06540798031152e293c066825c85731c7465c86cd133e276c4af936906aa0ec47598c430a06211a12eca9b153a1c7400e8a851612091c65c86cd2146267c4af86391b6a0d6c6c09017103a3b542f888f510d2240412e8c0714c611341d282b9147208ec0e8831f00d241442d1852883a3257c4cf8ed511ea276c1498295078a01040278a070a2e07442d184f885730d6c40e85f113b6257c9b48503241d097654e871d21462a648848f970b2a3b620cac0f3012202540188985032a097407b852714c62a6c5508c23188e28e44128821153253841fb876b0de60ae42c694d884bb06544c280f3037b2a6c2898a9c832b00c4400839b15a2065407980f9152e261417a895f13b6267c54d8a3914c62a7436690a30e3a0d4c3838db5188606f454c87bb14ea173c12e8f2f0a060b547e68ed7108d06f638e876d27cd065600e8a8501e700740798195045e2a444c28467248a03dc8fc898b1991065600e80f3006218e41f180cd059e0fac2f689970fb2149c1e681950b964ab45ca81bc8b97149c3f082f5129e263c4e58a490b961a0c3428891190a13144da8f3d14ad26d664285ed0d9a257469584c7139906562f68a5314ce0d6c2268d2b032a2ac21e6c5ed05ea27dc4bd89bb156e2974538835b074a11349318d1d071e15848268257021227041e68683111a221c3a888b1186626c678183da932f007401880f307c60fac16780cd19e617b436b82f5159227dc4bd89bb156e1584325868315c61bac9e4479787520e7c1d58a2f148e262450a46ff80521c141c846eb8d061c7436786d118a6042495880290dfe23122ceca531cbe2ac21f5ca89152629343cb899b13ae256c17a8a8f1ef62e541f586831ffd0b3e01883e3003a03cc17a86390b3a1bac3f0852702861d341678997135726ac38b92a8935717b44ca92a9135629241ad90349357321426784d709aa318c2f68f8d0d0a1a0c5d18b952016272ca47887511220e9406789070ab327342ac94aa932f27dc4bd89bb156e297455f8a710d061a1438b90a111ed1bae2ce85ed07c6007407982f517463e346228995132e2aec52a92a913ce3dec37585610d0622324cbc6c519860daa4caca531e3a2aba2cec03107c600740798a93149a2a2c2ce87978a4e4b4a2cec01d01e6351a1f1c01d01e60254018898508ce1e5c1f180f70b3a262c379888f911e1634a76498b8f6a1e9c904459d8062149c3f0898505ea3e4c2ce87230e2e29a455f89e7155e25ac4d5895d867e31dc341868506be0d745718c53104a21f42658411291d16764c28f930062149c3f085ed05ea0074a098b6f0b3a) (ReplayFast.packedGroup 6 0x4cec19b40c3952629749238ac481130074016803b058a03dc07986390112257c4ed899f150a2a5c5508a6315360e943669017104a21f441083f708221dac3bd888500c230cc453891b018646e42c987d704d62234346845304b23264086839284d7073c61f826b0d51030e0b98b2281130074016803b058a03dc17783d1011229c453586cd139e254c49b8e2e8113022400e82c519e600cc36b803113ee2adc56280c3063a1c943918a2f15060cec22586cd074a2e8c2f68607190a0cfc12c87cd0e220e4c1c685090c3e0424385433f874a41342f6856105722b8c44a833e863b17b455b89f700660c742258c63074a413415c85ed0ac23a7457188950d9a0cfe5d185ed18ee405c1ae8353138247aa18ec98b042f328c37940c381e63244a99817308d20fd41f78209033a2d3a044c0892a0229c2044cf930c720e945d1803301860224391871715722abc4f3882512ba21f44108411042d02261d28ba30bda2dbc0448561190a181c18e89eb1572308c70f900b09aa3e2419f838ba09a074a19fc3a5190a133c80585ed1c3e27ac303856108a63bfca828891117e033c2ac431d9a563a746238825202e21f41ae89e708223b42044c0891561030e1d2803317463e4c2f683d1006227dc55b8ac5157e0ae42b0871718d23a74571888d0f7a16c4523831d0186112c82684791d620b443bc86e28187024c4848abf0e2e2b140618904863b03cc0188c912a6605cc00c8f0e85df03dc00e8a9314c20bbc18e8725143e00746118821122a28da19dd3731316548a18ec01d244600745468a6115263a7418e8a8885df00742c342c5951e27bc4d9897315662a745368ac115921b341d2833f18ee1a0c342835f06ba209443e882108223b4410bc77b110a096422987cd0735074e2f68e1f2016133c4398885113e27341c78b2d0212036a044c971156d00ee00e802d0fc21c7404493e929ba00ec49292ba811300b404485131535022600e802d0fc2217c31c8089022200cc5d181d313d62ac45628a6b224e4e0415c9163098a085c225904d21b60aec3e488912a0a132c4e69144857752b47af91512289085e562801d01e600c49b988490fbe16e46f6900d0df608d490541d382822adca4488208223085c54940898fc248cc7c98111011200cc2f68b6f02822b1453587b91572458c2098411281240a4a82408986762a32016c01d005a301c15d8089180205de7c9836a8113007401682bb045e301c7c9884f01e61f840ee8acf03a6164c04489db133e2a1454d8a9923ea293c0bb8c7f073e3abc80b8960811300740798031005a301c7c9884f0fc2077456782bb045e074c2c9846d28260224546896f13d62ac455c8a570bda0d6c2b082c508964b3c5148bff0ed62c6c81486ab18c60bbc49180c725fd0b162c988490f7e16d471094ad0e1202ac59e40899f26504c16281411d3a0222162c12d15110aee4278461084a20cc8c78b1a83a746e49fa8fd70022003c0099413028224d20b1d0511fa1041e17082c2805b0074016822f020e2c045634107805a2b0c00e822f153e041c522842b0fc229bc55a81630e422b3c516823b16d20df406383c503a5074611d83c506f9058e522801d1522058c55e801d058a2a420b1c6cd0eda1b8c1078c9b16d1041e3f081070e421c7c56781631459041e54f801d152217b455a8ef5045e0f4431c8561020e4954516865502c71eec540410786a61f842f689f312ee2af44d38b0318d20424068887302c602f2016c81f003a00b40838a8d12de26bc4f58ab1153629ac56091270bda201c07b8a4106a63cd415c8b0114ae44fc68e8ecf157209646024107805a0074083895f13b6267c5428a9d14c6201c07b83a50d9a28e41a98c431602293c89f844d1a3a38c454c902b04ae1c5c6348c6a820f00b408381d10d9a00741b5880727f9041e01681d1020e0aec580838a87371c44874838c8717249c56742bb9d3a2c042f6856117461b344f78e6b06be0d743c741079566201c08341d1803a18e44ad899b1512488c5308a8f074a201c51b8353160229342268e07134a38c41fc93b72056520412c83330a6a2342016c01d005a2a345588a9b224e074415cc50b0e55074600e8a8d0e3a29ac558863903a23604a5682b904b2114c65f42b98bda15844f589af12de2b8c44888bf18a6273415c90170c921b5c37541d19562007454685ed0ac227ac4d7896f0fc218e43e48ae3112222fc0e88ce9058a0ae62f689eb135e25bc7c98ab9103a405c70f85c883a31c742f68353278a31dc3758648805b1f8400e8031005a033401d895f133e2a1454b8a4f14c6428c15c835b089a0e9438e86cd14724b3c6da8d2b0be2360465c8b091ec63b541238a9911ea08ec0e8831f00d21fc42e3850c807700ec38e8033025a05063e08b930bda1b345b794ad16122f745d1856104b22cfc5718c8f113623143b68c7f278a0eca096c6cd0b4500ee3f0895b13ae266c5448a4d14c22b5c3e088f701021a0c01d402d8fc20074079802d12be276c5428a9714c6428c1d2871d0d9a27145108b0904b205042c9812d147210ac0bb823b16d20df406383c5140e075c09080ff22e6181a0bbc71d19721f8454c91f50eda31fc06984cf0766143447c88c2825b298c3f090a30e3a2a5c00e8a85006a36041d2899f13b6257c1a98c43025a3b0a0a0c9b52371)) (q (ReplayFast.packedGroup 6 0xe942268d1d20ea032428a810f14ea4da427c8a39200a21aa087cd2d09aa140c8b98604819315a458d864d0f463be44f64089804e00c480c803b003a03cc06487bf019a043c603879b19f64a4437980a3098a3fd427187670112067c6428ad71b0204b2087c0271c76009c80c80c9159e007401d810f00661efc3a68639174617b40a1856102760d6c0b689cf14da29a415c8d81295a43f412c8b3f0d8a387c5718cb7226905b65d18143027617b42b083a503a504ee2f685611396292452a82b9295a43f40b68b3d06be4512087c01d0f7e256c4eb899b149a2a2c36287070a1623dc71d8a60819300ec01380f300620324947810f019a14549fc801d004e00c480c8acf0076033471d80f3201e19342258639028604ec5368a691492496c1ad8a5f259e13e450d413b8c72007401d8027006238ec80c8acf028603cc235900f174600cc066864d033e112c3a683a5209a50ac0b98acf0bda294c52c8a550572496c70f8f45149613e44338a190082390a087c031004e032471d80f3007611ac807864d0a96067c947844b203200744ad89d713362a245308a4d074a0d6c066851515ae34741c7930f04b2095c084817513821a0c30d88f7167e1c0425d84c525d6043a064c639003a00ec0138031203238ec43580f30ad202240cf8849019207d40668515025a4fe45678443198e050c0b88a6d14d2496c52f8543027613e40208ad11f2a28ca0b8c639003a00ec01380311c76406443580cd0ad214540798089033e212406481f5025a4fe4567803302861d341d2817103a705cc0dec44d285505ce1d282b9174605b470388f704b21c1434b8f4282e34064567886b0ad214540668e3b003a296452a925b149604ec27c8e85092905b6226845315c6224445f84408287294c53383cd055a0d6c1d28f0a827f0d6c1c7810910da030c458816107b504b62a5895b13ae2a245308a4d074a11341ad8e07261e0e3c12c810902ea2704341861b19ea1b3c25d84c51cae043e54584f9099229ca064c19f019a098404580ab02e2197c4179159014624e45698baf019217b46318c85018e03141c180fb021e3c5c01489591f4612b41c88f1b167903265308a4d089a49dc987810f05260a5409f81c4811321c48a593f5001e00447eb808706b617b400d88e7005e240c1d2871d209a498c68e838f0572158412c810911ee1d44224403b804e03cc018801d011200ec06485108113009c0798031003a04b404490df01931f6c2b3864d1bda05b4a714089804e00c404488430192159c59b87688193022423484610896007409680f3004e5144648800f002600447eb94670bda0834473802f120603241d286850d060fac303871d190a413486d82bb0f925334571833f03a61baa064c46919220074a28846128ce321426283a5089641342f68607001e00440098903005e239c07b8c2303a63cf458c4089804e02243ed82c721362c9ca0f4089825a00c49b9802728ba007407993f51922004c0088fd70a2a239c0178903041a050c3df87d11996006c38e8c85098a318ca568d81018e032436b8173010e0224a188f090f3a4fcc20f837f0de61d2c1e1832a82e71c746c094ad18c632141d28c5d02e641340678cf9292d05ce38e94ad1ebe1a0c34294af0576114c4624143a8ba32446418b270cf103260648c90825b009c01dd4b3163600b641c91a2804f0074013822f004e00ec01680f300621184922885310921f5c0b992ca804f00ec01680f30062009c066812d15422a6c52781bd06b6335c4298a3902ee050c5108725259e112c42487bf1b6905de7068a98825b00c401380cd005a00ec00e812d02ee17b495d8cf306390cde4fc820704c10c767c9881d063a0d6c52b431d903a311c7c2417780620334079801d15262a349118a4d0283311c54581410286370c50f414386920f045c090a504c1050600e946e825b04449f485ed257604b40bb89ef15662b044d9897302860cdc41086050ed60c749f7412da57604b467983f4825b04b45584027807600b4079803108c2009c0de885310921f5c0b991b8804f0074018802d00760cec230937301e6050401383b30a2603dc42988490fae14e429a898b0de514d6230801d0a6a107c57783ed02da53c48714539803a223a29ac5ed1f26318c40e8535104a0da45204535903a311c6ea451388c200740a1841f15de0fb40b685132529050e0a18ac08767118407980311566214c42487d702e63f5a013c01d005a00ec018833b028211849b980f307660fd4013841f15de0fb40b68513a1c608d411e82c2804f1f842f68bcd18c647bc6cd9039104200cc78d80d106a61e1440e802711090fd63f085ed246647dc6318c2f10560ae455c818b0ac240a44ec84d705ae54121d9c7e10fe9050623080f3006226ec55b8ac502822b2442988490fae32440b9c173213e3c3c2ae864c82831c740a0433b88c2488c1408111143e214c3928538866f0d6c63b86d30daa20944108f750ac2101c3bd80c2858b0e7c51c41438bda181c01091ef104200cc78d83531d8203643bd877d18ee22143698f9e8187221461988690e6204247e440899e6a3b049bf8c84807700ec0168a9f15962b0c00e8a91190a208461784c50ed654d456380f70de500ee00e802d0c7200ec16280f701125374135814319e6030a18ec4c505df08ec37b426b949a) (ReplayFast.packedGroup 6 0xbc63b835306be21f4163889d139a1424312810301b6318a163c87d10420aee3bd877d11090ae62f689cd073614241c486248537004c00780111269078650d83bf1401074e0b981e1004e007442a885103a50786013885502e60784893801d151a2a6c013885115821c7442a8a6b13d626bc4b78ee302db3ddc43e85ed110a05b44e688190a121d720f0c173004e21440f08c2f153907860138851003a05cc42a81e10bda0a6a157c2af2a610a6e328829b25450abe877868a855b1c747ad429b903e181c0638c2f104220945369233081e48bc52141f38f525344173881082e7059c00e92bb01a607cc0b3802702e603dc1068c91045f17743eb881310160bac951420d804e11a4a844173803a2a4c55085ed004e1a440b9846103ba21249b98c910ca24a8c3029183098a0fb415985b883e7009c4288855109a05ce5648ac50f821c7436689bb12f627dc5388aa10e0e142c0b988f714b905ce5648ac50f821b3438e801d14e200d45508a930e0e26ec4bd863907a21b3438485090a1617b440e89cd119624047f440d3803a05cc069811195222b0c54f924714b5034e0698173004e1a4408880cd03e608bc56087d90a4e2124694830d041908be31c801d004e1a4408880d3103e05cc06681f3045e0a6c29384d28537207c0f887d910920c3440688130ed617941498a6321ca293a149c5ed0d9a34ac1ad8a4b0e46141437c92b0845f2a3c293826a841b2eec40641f381a605cc00e881f004e1a4408882f50fc207c423188490f7e07cc546896f135e27ac52b8a9b06b617b438e8649103a3dc47bd86d1112604b41548459223507ce61780d282e7044406980270d22119c424831507da0fdc3ec881f10461dac919817329a1034e0698167003a4aea069c111004e1a4423388490fb2059c9108acb04c62b1401386cd15421f6456489bb003a2a4c3df82f50d3a48ec38e8bdd0e0e142c0f9923301a62afc8fe84f70fde11b463482d10ba20cc446d891083e7009c348809503e637c404692a309c639ca0b3c653004d0446013884d10aa21440888ac315962b1c537876f02ce439452d4167822220d45618027109a2b2c0b3907682230074013884d10aa214408881f1a576074e97d86cd02ef30bc1b54111906a0442069cba31f2617b44fb8ac514e22b2455f84f716b2034ca568b6f074a31a414d85d1121224344e68fde8223009c4268167022205dc54d41118222059e233816706220fb40e9909b29a1074e0138173a5460bb42dd416d8bda31dc36786d1018601fca5f41118222009c428884d2529059e2338027254616ec15784f4822300740138851109a04442338ac51592488491d871d1612091c0b392a3190a13147394167958a2b243e0871d0d9a48cc0f841538bda0e7c8b78f351c3e0ae42b08b0e821f077c89840f3854a0f72044c00f1e1e388400783510ad900ee5478cc31515009e00e803b004e08ba018d4450c09009e01d802701e600c404487db0193159c0a9876919b200541604089804e032400e8089007603cc018810f019a05b40b3895f13b6267c5508a4f237211941ad8cd7028628e454e882510423dec3b586f31fca1bd42628a2125fa083c302825107aa205c1028e8e82cf0074013803b011203240878167006203cca25816c82cf00c407980cd003a05b436b8c910922050c3cb81730f7e36c40b34173956e2b2415c871d14ba0d6c4bd89f7295a05cc8f34167956e2b2415c871d033e29741ad89bb12f627dc36b87c90dfe192c57180fb0206187c3758a150e1a077c59f81c50956059a0b9cac90e3a52b455b82b914ba26ec4fb845719f22314325416d92b6275c4cd8a85152629349fa819f08ca050c56b8a8f1ef604b43e39332825b0d6c6c094ad15ba1cc4583825908ae04241ca410f8192022401d94dd003a00c40668639299e33cc55b8a7114ba1e5c09640c9803a022401d80270e9a03cc31c80c910c618e400e80f3004e1d3401d8089019200c40a1810f1542293c0ba8a98821f00740448031004e18e4079874d007603240a18acf021e00cc2f68ba3132a0ae40b68173091a32144128f75033e3c6c41084070afa2c34571817515763d8412a835b1e8e0964a56929d072905d63628cc306f105ce00e803b011231120b8c7c9108d05b61438a5c8287214c9ad410f88da03cc00e895b13ae266c5448a85152629349fa8a8b06b6067c38b86c5103a3dd4087870d0e12187430c87bf072a537c22b88530c21043e2fc85f704b2095c59e8add13821a0c7f988b30e0e07642cd86a681935374a6785ed021e0324534813b9e3a2922064d4cf01920e94096c5ed174600cc15c856106b6113468e942b209a0e3c12c825715c6042445689b11da1043e557871702850326529894f131e272c52e914b14aa067c38b86c5190a135c80582b9184603242298ae3111a2c342d88e8120da26aa064c5ed129e263c4e58a5d14aa0e94303838b190902260188027007602243ed8e3b0ace0a3c4354089811200ec5278027006203246038a63019a4efc67d8a39041e4d82064c03b0112293c1ad80f32372067c00e8a85004e00c480c8a9d152e276c4af8a99019a03242258465201e4a3c97e8a630a2a0e9468e810f14ea13e432640c981122a64018802700762a5c07991b9003a406454e86c5019a293c1ad819f150a276c4af8e3b14c6))) (q (q (ReplayFast.packedGroup 6 0x294207bd0070df608f411a914d0193160c03a4089834a068c1c7403386b638fa013c3c5219500760138691011203240a08033004e1a44044816d003a059c07b8447148a19448d485c5038a4b2a0a0c03302ce05020b6c033004e2154426814194de2b2c07b9434827f0e8c50940f7806602244c28510806702240138691019202240b98033004e1a4400e813f0b8a05043e880f70286537c23093e509190506013869102ce171400e8a8f153a074c8f1846503c629641ad92a3025a2ff4a688e0f157504fe0448173006605040138691027e03349c487d12546055e3cc8dc9101905060138691011205cc00e8167027e0334019869d0c722b2454989f7137629745508a71254e1f442f6835b074a212494793e50a2a2afc9318c6521121b1438b8a15021609645b783ad21ce4c4209fc167004e05043e893a3254504b617582f1094900ce0448173003a059c013869103ba1d3431c816d027e19442e2817703e21efc42181f302ae4a8c16481c50e3a00cc78b819f0f7e1d3431c8b93025a257c1628a391ef6360420283731b3622ac4498ee5060104b638e87bf1726067c5d1812d1ef5071601386912546078c2e2801d234a1294251834305ce0b7c17584930786480c58280bf01ea07120abc013001e00448dc890311ce00bc38e85ed06b620747b88f7b1eee1b3c3688893160e04b403e845902ad07ce0448173003a009c34881dd019a4a8c0b6817719ae20846618a370ed64cbc54541f182da05dc01386910c7200740ee8167027e171442494df08964a3c9fa800f002246e448188e7005e17b41ad881d1ef61b3c3688b0702124bd40144177804e1a4431c801d03ba059c09f85c502da29344a7898f1396293c90b871d2296067c23281e329be4a8c3df82c9295a3604a058177072e4ea41a184a682ef05dc61980c306be2c1a0abc157055246620b6c0270d2205b40ee80cd02ce00745498a5d154229c424888490f7e1f743288c91033e078c95181f1072e099a0f8c2c90e3a3604a56835b0bda26ec4bd89f702ee030c7578605148e13148d2950d094a2afc1a186c5168a28ba0b6c16703ba11b4013801d02d907763f08167004e05043288ff682e70224013869102e6032604a87db0192159c3ed80270d222d34951864d28a652d20e9c01322a905de827816b0fd905ce013884d10aa2144044814102e629649c38ac882e70074013885110aa21340a0816d8c7204fe3a6869d027e05b45318a49139e29844c989530bda0d6c40e8f711ef63ddc36786d1160e0424014913512b207c20b6d34702e60d6c0b64173874a05cc1ff844d1ee23474632887d07ba0f7c0ff80b5119905ce9a3816d929e263c4e580d3149d04fe5508a71152627dc4bd89bb14ba1c742f6844d074a0d6c8269089071e096412b810b021227047a190e71bee4384a56813f02d715f46424141803a2614a3591e319224fd4009800f010e240c473802f003646e4069cee302d902260138691011205040b98177158e1f5c42480d3019a546c14740d382e6009c3488141011205dc56387d7109200745488a9f0bda17740498ac301a6118415c81f302d6097c8df874907ce34ac1a98a4503a608c4a72896483a701cc9ce928721520f8c4b2416b811205cc0bb8ac702821f5c01385dd057207cc55e81672a6a2b0c00e8a910d9a0d1440987130e8605ac370417781122b0c0b392e282e70224561802710a22b1c42692e28283022406992cb041a296c1ad801d15862a447358a9e811308bc013869103a60224066859302e600740bb8a8d1536295c0a081dd06b617b44f589af12de2b0440e8f7b1ee23ddc36786d1160e0424014913503e31c0c7a3839482ef08bc013869103a60224066814102ee07763eb951a82ef05cc11786cd003a05da0a0c22f004e1a440e9808902e6007440f8c7503e102260b9822f03a6034c013808915360a6c52b892508ca078ca6f87df02820e5c1d484a7069228a20a0c29b004e295c49294df0fbe1efc1ad8691028228a412887250a420e44a01880482830a6c01394df0fbe078c2328a5706b60074546834917a2043ca318a411842283a044c1d301a609ac04491b914c61b340ee94df0f7e05044e28a20828346e401381e308ca0074542834917a2043c2528a39140e0fdc88b4089845e034c0e9826b02e6007404482af02820a4c0ee4141804e1a44066801d149a4fd40ee801d24460502157ca49248e2982135c173045e074ca6d801d103e11b40f8863904d60a4e2f680270d22033462382931a5620842f2835b0ed6205452a94d105ce4a8a044c0270d22004c0088088845f074c1068173103e034c0138691003a0abc14d822f14d611844249373057210841f69381056613142dc422f855e074c069820d053605cc1178ac11dc62b0400e8a8d153627ac4d7896f02db1c741d2816c85734a8c01342af855e05cc0e98c2f004e0ae41178a6d08c2234c32892a32306463c1f682e129a10ae601380d3041a05cc00e8013185e003c008801b01ee4fd48dc85ed1a56311c41083531b421dac78495290de6194427942af81a605cc00e81d3185e009c106869d0c720c442c9822f055e2a3a117c02701ee08ba157c9ef136625cc54e92251a561b341d282c7139a142415786251236042c1c388750f9a0ae2188c01d23724fd4009800f00221b342f6890311ce) (ReplayFast.packedGroup 6 0x3c241e0829106f6312c83f437b878207aca2a837b028911ae12280130022003c39f89290d8a00744f084498bea5002122c349003a27842fa806310aa0044009800f007e00e414c829507820f1c83f8103048a33b49fb42458bca150c40a86f10489111e1a487431aad110e0ad8f0c88830e441c9835f06ba52121fac0ed03ce051a0e6c6630382023c045808d09de46e400d8fd71206239c01786591a6e19ac4f082c92a1a1ec48bc867d0e261bec31692cb041e08f483f8f090d46520c35081cd0b9a07cc67f8dff1866142412a8b0687d71a843518e4115c6173445688bf03023caa1f3c06f056e45621f1c8591aa90f6e3cf912e87ab17dc7ab43b395de107c0bc909900e2063c44b856b250e50343c987608737042459f870f0e1a1f2474c438b833a19da154c2a91eb22ab21bcc0d50c0d0dae21a87a520d10d462c6838316da185433841ed8d86065c0f6433f8aa21f2c3aa433ba136067437d858d097e4a4c03a43378782519205fc01d13bd02962f788251042181416d818b0afa30cc4398061113e23c449083370676036c1b480a5017e207219dc005016243aa19bc5ef0c0a15f426a84c70f1a029406d80b1015e20743a993c2814b18142be8ec1014a2c1a198c005015e4f0c7db832b8b3e155a18ec1d5030a120218cc06f0ce90c2e15183dc86030ff429e42e794ce282c9318a52858f285455b8aad19c22a82162c01d04ef09dc1788a8485732a945568775154d0abe6e88a9485532a0c26a8abe851f36241c9427785e2356a135ca07152e326453142698b4a0b52133c2510a061f1c38742078f0243da0e0c7a519c505ee27f850315c905d6256850c82832d5c3f7910b05a2099499f413786a62d4a066c833085a34d205fd0250da61e32052cfd306ae3d743c6406da1364672032c06d007a01941e38bf5026e10d49c78435078e0a0c42784a880cb00f421a826700da18b41e3804b00ca0d0c19e807504d2038c09b82c70d62033442784650945019601e83c717ea27e411683c700960a6401e843500da04dc0328260807b01b4133862f017e0f1c025803d0042031c1358d85038e077c05287130e8600741738175028254440bd417595422fbc55641418d461aa42cc8e3702ea2a54554868502e22e2c0a041758cfa04a66618a9c819b137c009850f055d00f61e390cb007a071c036862d003a04a41a48743019904a60948311152504a61888a8b050205d452640cd8252052a01ec06d0c5a18bc1e3804b007a14bc295826b019a0d244298c8d029500f6013806d04ce081c01e80950381099e05f83c701d607946c24207878e432c048806d038318b431781c102960d24066414b878e012c19b8298807b01b4316862f078e012c01e80e3001e09ac133833d029607063a180cc82970a644f880cd0bc2203c2c78542819b0074066403d803a00f2094c0bf00960f1c0a2833d00ca0dec4fc403d80da18b4317803d0e821d0c066403d80960f1c0e0806d0c5a18bc01e930d019900f61e3804b121600f403a40cd85ce1a8c1888e12807b0f1c02583490bc227d42a184df007901b605f804b078e052c360806d038e03bc0638bf9003a09dc05f86c100960f1c0a58bf9025203bc036820703be070400e81c7018e42dc185930d046e01d42f080cc840f007403680bf0d82071c02583c70296038c07780c717f209dc10389890199081e1e3804b0692176c14c89f90a8e081c287803c84ef1d043a180cd819a0b9c3518311150a2a1c30f8cfe838308b48e180108377007434d406d837602fc02583c70296038c0778129058e1ac436081df0a1e004c23180bf0d82012c1e3814b01c603bc09482c70d62077c2878013067a10d4427806c8377012c1e380bf0296038c0778129058e1ac421a832b097a01d2095c5910ce104a61e380eb03ca1f8a05fc12b017e03bc30b858d123902fe162801d0e861d0409580fb078e012c05f90bb038e07ac0948bf5019b0b9c18e82e7051e0aa40668cc31541033601484fb190a357c35440bf858a06ec09580fb078e012c0498091037e077c0e087e3018e03ac05f852d0a2a130486a82b9019a09dc5d2866e819b033418842b9950a0a0454480cd063102fe0df82b9060202fc195c4df06550c060df82b90e820c04195c5890a810c76542831999b62a1a188c2f10c0d0c0600c8c0a85e317bc2f68a9485cf2acc5ba8ab6858f08b421a91fa858b04ac1e3804b058a024c0ef930d19a20b1c00c8bd6858f04ac1e382c503be1f8c075804b012642dc18582370b1201d2162c0a501c6045215cd1a50ffe01d2157c5d50a850aa65548ab319b62a72147caa5155e336c54c412b82560f1c147837e83e319f40f8429390a62e22147c01d0c5e03ec1fb8435104a2a8455b8cdb155909ae3a0930c84d30f1c5fa4065812a024419e829900ca127a133d1a523a601d2052c04b078e0dfc0528299092e2fd466887e30c5e097e00e866e814b0f1c8b0825f078e0e0411680a50122098212fc3c7070208b41bf81eb03be121c24d8261012a0c64117c01d0d362122106c017022902961e3837f0862107c052843317ea33443f1862f04c2007404a83190d362c5429385aa83e70edc1ac90dc83e3321467f86a1098a09a20eec0b103162bfa0e2c4ef1b9905de41981738cce3fe20b6c71f1075059e5289045147505064d189df1ef2)) (q (ReplayFast.packedGroup 6 0x240c4738ead16d604244e08b3f19fe308c7438fd712fa0a6c4268e6c84070044009800f0352261c0318da1003a2784784823b222246e483f85f5020633b45bc93f680c7054c04392cb074a018c64882031041094e40e87171331080e0a9808705324b2c0318c91003a278443e800f0022004c61182631206239c017878921ae1dd43bf888518661c5c101835d25b9080e362847d1182088c74686e5103a0d7c58384ad095e1c34383863d04b2169c3e740638022003c00981a9130e00744f08d370cc63f5c0318f09046e444425e40638022004c00781a9130e34dc9658153010e0a640318203105a094c13e891284a7080c0098011001e00740d489870cda05e469b88391fd5080e03180130022003c1a981a9130e198c7eb8d37059219b49658153010e080c00d84910dae0a6400e89e11206239c01788331aba1dac172829b1bc6461c7438c7f1c7e244c10c83f907be391c31d8cb480c7004c008800f06a6054c04392cb07620d940d489870cc619b47eb82030dae0a6401c8d1700c60fdc7e2834f06e636a414a80c720fe37743a242038022004c00781a9130e1b5c00e89e10072018c42587ab18323f1469b866305d23f5c14a874309264fda0d4c013001e00440d4891306b600744f08153010e4b2c1d282530bde0a6448188e7005e20743028f670c7e18f42598e070a9615d410186c50d9a391c6d0829b05921e6c8a641a982a6021c96583a504a600744f085ef04c6004c008800f11ce00bc1e8837706a60d7c1ae8607018e181414b863f0c7a24a40c184af09aa27344368b07115e227c43b815f01b601240e581a902490dde00983771e12094c00e89e10bde00440078607018e0a5c494849b12fa10ac92f907f191646e224dc5ef20690a5e784823b16d20a5c1c1437782a6021c1bb8c2319210dde40f83d102a6021c96583a504a600744f085ef0532004c008800f1206239c0178c430c0a207431e84b30da21b14815857509760dda129c0110026003c00e89e10bde4b2c14c8153010e240c47383a50c0e1814129891318b60d6c70381af015a207425984c11679094e9658153010e0e9400e89e10bde181c06380110026003c24d897d05320f4425f847b08f2061c0d382531de20cb461d81d31e1210ac5ef925f1fae075c83f4253803a27842f792cb0c0a054c04383a50532004c008800f1206239c01784cb04a630cc44288ab111a414c24c84af1399132e00e84c113c112fe1e892cb02a6021c1d2801d13c217bc30380c70022004c007849b12fa12fc00e89e10bde4b2c0a98087074a181c0c5849b0532004c008800f1206239c01784bb04a6130634391b8897f0fdc14c8153010e0b2420582d31e1211fc92f907f03ae34d47eb42538bde181426585750c86414c05781ab115e22b44348ae3139a094c1c644bb8c0e062c302890311ce00bc6018c3306a641ec760881d040612cc583449b803a27842f78153010e004c008800f1206239c01790590c0a21f45ca8821104a0b6c2be8c33110a22ac47e9053095e167c4e685570ea6207214cd1b9089600740a980130022003c14c897d093621c4784800f1b4a2e9224dc153010e114c22a849a893b5304066449b80260044007835302a6021c96583b1003a27842fa890311ce00bc40e86cf0da22dac5718c5302123e3a14cc15310e2054c043844b08a6115414c44978022003c78494b902f201bc2148d8c8533054c043801d13c217d40088013001e240c473802f16d6223441283f70822104c1f78c3302a20a46321857710410916596810310360d7c1ae89c10c49054e1228fd70022004c007803900c600744f081530e2612440e9834905320f1c25e426d80260044007835306b63c245c5891282a7054c24b93f7003a27841228fd7097a345c0098011001e00e436083c7028a18b406391b918c6261a0a9c49727ee018c00e89e1048a3f5c13192cb0026004400789030072239c01784bb20fe01941e38f0906a60e7c0a980c706ea0dcc10782d7237206ec1488cff19b62dac247849d0a12042459f884910c209b20a9c0130022003c24b93f700ca3c241a981e51a2e09147eb92cb1206239c01784bf1252377424d89870e8646e40a98171003512ee00e89e109763f5a25fc01d13c209147eb8741093612f683f84bb99c246e224dcd17003a27841228fd708da4b2c0098011001e240c473802f029607946ee8349130e46e400d867d0d55125e00e89e1048a12567eb849399ce46e21bdc23b25fd091612291b8852f2f4c6484245a596004c008800f120600e4473802f1a2e00744f085f5048a006c1bd8f0906a60e7c40e86cf0da20a5c235820f27ee124c83f8103191607cc3128fc90d122702249c62f17f10a5e0098011001e09141bd8f0906a600744f085f5103a0a5c362892889231c749654297848a0dec7848011001e004c00d8353003a27842fa881d25960e7c2fa80130022003c481803911ce00bc03186cf08d64fdc3a08297078e41fc0818f8e88d72dac38e85f5184a1414676868907350dee008800f0026006c00e89e10bea018c481803911ce00bc35883c119220dec14b871316d611ac3a093f7184a14146768689091b0e6c243c6cf25f111ae3fc8c9086f70044009800f041e08ec4ec8928848b00744f085f51a2e018c42a80130022003c01c8349048a1d0c9fb850508d6) (ReplayFast.packedGroup 6 0x1845a886810bfa3cb2326c0ef2039192e25484a1036e377a323cd370f62424a318c7db0fba003a30ecaaf15621db455946199a562a322a8c5512301184678b93408bab288c2f78a1e8b97298c51089a5149d0316062808a8b933b8451f45c588ca12922dcc42b16d20fcc060818f010d16c60f5885d095116ae39e8d4c8b470d0423184a68b3f28a43ba8a268b1f13a437d44f98b22426c27c45879a6a10dc83c4507889e11441fd91b486a33c8428383508aff0d4437d4513874e2ca2095c12b106510f621e85128aeb007470b456d81d63c12294c52914bd15a641987af0dda2db22b3c173109a0a6207bc01d109a19c2004c0630f362dcc004819d01ed0a6614c883281cf039c04541258d260492035c73900d5157625184a9061a0d322acc5830b1a09f2092c695001d037e0928127015a037a2a1c7d30faa003a29ec629058914e638a87c7284a1fb200dd0db10fa006a266cc53099a2c3213cc74304f114d63b185b50ecd14be3b187690b0a15aa296c6210c4a19f46e8452b8b1a185a0a0c71516061e0c0a04521a1a6209228ac57522c61a840af85951191144e6a188328a2311a4233800e89ff173c66644f987de463c0c9807489ef17bc82c86051f0203540658eba89eb0afc1f944eba20e03bc8d284eb0c2d137e2328463001d134e2778ae689971bd4379823d09e201d225dc4bb15491306843896a897f117c00744bd80ea19c41a1945489771ca4554408d954a2a9c63f8aa88117022c046408f878237ec8d294a6811b023c046800e893715fc3b04497a306117c252449583d618bc360449395161ca4547427984f23dfa248c2df069911de5b28a2a88af0d6c52743eb96121f040ff8b4a87af007453243b38ea618f21bbc3c7174d0d3e3a08bb88537033414cc6690f5d09b63cd86f30b1a2faa133c6691ab9074e9f68a8e839b10ac497806f00e619c20d4c865142105de2c88832810f10ac0434153950e318c54a4087a30a42ba031c42b10662dcc3d787b103262db411a892e80732f9c545402f8ef6208200dcf771619004e1ba837103160b6c6f54011996a1812007c01d13c207340098011001e4b2c0a989290d8a006c648881d00c6509c473802f0072433c77d89d90d8a1c941d48251168a0d7c1ae89511762169425686470f9d00e60098011001e4b2c0a989290d8a00744f0801b192220741a98f0900c6509c08d87251206239c017820f042600e44c3808717a632ba043c013001e00441ad891306a63c2400e826d083e420201cd0592812181426786df03ba20a200dc0130022003c0a989292596018ca13872500363c241da8353043e32ac1b8876b07ee20cc427808704a241ec237826e80374b2c0098011001e054c4948063284e1c94358808700361dac3d08b570536083c95981d316da2eaa00dc01b007100fe42681768073018ca13800f002600443588087134a244c2158b69195e031c487401b8026004400781531252018ca1392cb0d62021c362801d0e4a00fc01c820f281a090477d86e300e610ec262856b18e220cc00d8747109a1db47eb85e90536150c3b293f70f7e01aa0a9c01d13c2018ca1392cb0e4a004c008800f02a6261c2f781a912fa099c1d482510c0e031c14c86b108562da4043820f04de0cbc67281d285330044009800f02a6261c00e89e10bde018c30284c5035225f478483531a560a6c3cd827d0df615ac039823e84fb1e6c79b4267803a2784009800f0022244c0d4897d00c6509c0a989870bde26941ad8087103a213c3668c1105361e6c5b98437229906a69658063284e0044009800f02a6261c00e89e10bde240c473802f20b22094410860503160b6c2be8b0d0352244c1d482511c0e0f5c7a393c30b3e18fa0d4c0110026003c0a98987003a27849658063284e1c9441290590316208416d88e7120617bc302857d1112247c61988fd1156221447686d7005e0f4482984af139a136c695878d04ce155a0a9c01d13c2018ca1392cb00260044007890311ce00bc0a98c9104fa0f440d4829910a6215400d8fd724aa46e467f8cdb0bea2dac14b810b0cfa1424191c7c907d50a660318087104a0fdc14c840f041e32bc78442998826018ca13825125960ea43928c3d00260044007890311ce00bc1378271065e0c8c237847703a64b3c42888191fae2d1438688210d521694880851b291d09f6009800f0022244c965801d13c2018ca13890311ce00bc8dc820387520944703845708b20d6c5b593db1b8506a6965801d13c2018ca13872500260044007890311ce00bc1d482510352080c00d91b90bea0a5c3df87c904fa112c967839310320d741af89bd25f10a5e12883a90e4a1c2440c8391071a06b4367870f049633e4081810913822c1c7c58f4a84fb06a442483db22a606ea101c01d00c6004c008800f0f261f444d0876327461d8437d856b0afe08fc8eb8461076506a60a98c91003a278414d86cd104a06a4230849706a620740e6c5f5237106a61fb80630022003c043840f1e12125c657823d22ea24ba0a9c063284e004c008800f02a6021c4d28913035239b414d925522fa074a0d4c013001e00440e693f7003a2784426849482a7004c007801100c6509c9658c1b1dbe006c90f829a80c746e410192cb0532054c043907b04ae0964a5080130022003c1a980631b4206a44c3801d13c2)))) (q (q (q (ReplayFast.packedGroup 6 0x3e4c44788db8a0a4be467643058e1a0c1438348ad903e223c2fa801d05710aee40f953505762254402cf9317da231440f801d0572194644780b78cfa209416d85f50c4634ec3518f1b103a18fc0d180b718660f648e442bb9ba61dac15d86510bca2012328c2bb10d619ec40f801d0572340444742bb9ba621743b5852711b61944ab8881f0576211c4358dd3063e0d242cf88630086390a328c81f003a0ae415d88471ba621742368f9317da23143b585e5115a23dc2cf886311f20c7c1a3915310e220942f7865118522074128835b04e6026c8bb48f98a4e217446dc8c911b523de42e834906ed19468a98871103e05fc03a80d520b2194415c43778bca42f215dc2bb10e2374c42e83770c5647842ee9153068e149c46dc00f17a620a21bbc1eb1ba621743b581250682118c1bb88da8577045c6e9876b003a0aec473c5e50c5e201a15dc86b103e3e4c5f682b9104a17bc82c881d0c0a062c058836909aa036c55c89e7113a0aea46dd3050fb217943a4880c91a7003c464c5dd117523163c4877b157122ee4298cc4915b1c4c84590b0914f0d1c8a9489786ba3d7244ac895155d219e4338ab90f165412433c77d0eea540a2ebd1a5090a175a431c86710c6167a44ac7751561223e54d8775153121c65468775151521ae53e877514f5219e5178863875254d242fd4ff147d211e5078775141920ee09288489053078c2e24807a3c2201698281248fff0d1485e47f98f52338a3fac6a10d4615ec62847e98f8e1f94a038f608fbf07ac42e83768fab0c341c247d38e421a2e5948819168901b6036868a8f1f1e3c52e47bd9496339c52747a390321c0c1c8461f8432187c7e942cf8bca1ee2122ca57059e293c3d1801d14a217d428b869d048a159c3ddcf171a55091652b8a590f8229543b68a5b0e52493c3f682450af205e45a587ef0ba22be45a847b98e8632323d1cbdf1e2e00747328a50859f198c52b8a4d0f462f7c2b382cf14b11e8e5188a4d003a294452b87a18d9a04da3cbc7d10cd234d4a4582668f1f253c2f78607104a062c30288210afa272c16d8c33115618fc057815f03421a8a3c6c4db1b26174a3acc5ef0c7e18f4198815f00fe155a396c7950f4a1eb460747158f06102c1108fdd15f5029605290588d570d6406883748c3f205c40d8e94899b3b6c37186e1043213320b1c72d065e30fc8288163111a081c68c4539a00e132a246c7c12a4d121e3ac875b0f8a1f0c7aa430b86b621a462988911e8e0c2a220cb5b09b50fae55b85cf15910f2ea0993a68737042c1cd414180be05021dcc71527890cfe2fb83ca864720649ec427b8d8a14e20eec02103b9091638a83ea83cf1ca47cb41798d9a0cfa0b8cd97126503a638a8170811703a4045416982d2022a0b7c16f01150386070808a81c7038c04540c18182022a055c0ab0115005e00b8178802b00540bc4115802a04520e2c3b9204504ce2f78f8081db17bc2bc860481cb03b43cd8aa11596039450a801d155a17d43c98ac90e3a27dc4bd90070ed62dac1d58c8b020619ec3448625038a29c442a81e70cca04ca0f3c7bf0f922124225824482672a844fb89bb12f60a5c517909b0336477409941c5942a040c4fb89bb12f605fc332844115261c1413d40ed8f3600743a88aa101ca28544328aac81cb1e6c550879315922b2c00e8aad200e079c55b8751038a11b40f280ed154217d44fb897b19fe2dac66d93110a1203ec59f80e481db2adc4fb89bb12f61aac54940e58e3a27dc4dd897b01da18b40729037029228bc0208397052e09cc3f486a0838b1e6c56581e7003a1d4455b8793155a2a842fa8ac90e3a27dc4dd897b200e05fc3b5874d14e233fc5b58cdb262215842849147064618b40e24323956e2ab467f850916d617d44fb89bb15260c8c13d41e78f362a8400e8aad15961e4c3cf9007091a187c0f3862f15922a8454185050bea1c744fb89bb12f6121c23541e781f611b40f38ac913ee26ec4bd878d092a28bc0cd8149072e0f0c523810b04a20d4c14b838d040635f23c6c78d033646aa3c6ca830a0a27dc4dd897b09ca28ba30fc79b1542187c315862f15264ac4541461fa00e079c3cd8aa1003a2ab430f866515261e34647867b10aa43542ec909b09be128a3c6c39707860f1c523905b145d187e55085f519da2a0a246c1e702fe1dac8a98a7115922a8438e8b6b152617d44fb89bb12f60e943a9827b0f92224443d878d091a00a43828440891b2dac2fa861f09191e361d2871d1526045c55089f712f6323c65293110c4203ec023862f09f608ac64a8a2f00963f0c7cd81468ea71a240858c8e8ea32ab455b867d15411ce606390588e632ca4511472b94ca17bc53047118e422882385c623184a040c50146ff8e423462186c4a9061a128a073d0a501ce0dfa37cc62d22791bb63928a2a810f066c69b865901d20b8404346eb9036181a36fc591094612840cb82eb00e91b0633e86968d371a6c3169225151e145c23681170ac20074554867d1dfa33fc63186a3209e165c2e9818703b222ec488430d861a46ba358c0ef078646748af8d3689cb0ea414b8ffb1ffa042c40b881927b237dc6838890898713ec27284c28d3729fc6738697803a2aa2348d17b0d1719b46ae467988c2128a337ca8f15522b244f789b312e60294188465391d223c4449888d160e) (ReplayFast.packedGroup 6 0x1844e888f1134e2a22437c86f104a080e01e894d0405157601e894d003a13ac03283c303d621542ae867912fe0fdc437882504072ab45178aa112f6080a4bfc01d12fd19e620f8678852f00f44a68296934f181481a84b10afa136a4d1c85922ba04aa3c7ca51149a1e3c529499f94421cdc54e4987807a2e8c4c3498d803245324c3d04922ed17561d485d48abb21540f58987280512a625482eb0ab925fe49c855c8b0f07ac03283c310b6161c43845d580ca25fc2758a1f07860dfc063801d0baa181a4bfc065086a2f4c51744eb8c5a13aa39ac735189925364a6899e84733bb411c8d3686db0db4412494d803a268c2fa8f8c92770d74a74486f904a29722baca9918962832271c46907da0fbc0b283ad15e22c943b044bd99c229d224ac5751479111e38986f3159d0eb615f82b702de05942af8074837f06fc3ca885916c22af45b9826d170a1cfc2ac41bf8f2a2164419842514b6300455588591c7a2a442f7879516c2387452241bd8b061d820b4c77f155d033608183910726206c0d88c8a807b00f44f940bf803a19a425e40a181e24a1a04fcb85106502763a185e5191a111c47b83490fae003c84d882880a70d2402940858e822b6a01ec03d010a274c05f89cb13b617d404e89cf003a0d6c4d789c31a5620744f586c513ce1d04a2484e3138e335c4fb409d936a06f2042c9a713b501ee39f944880ab012c1e381eb092a42ec0df91530686043a01ec03d089601ec23089ce80a70f1c4fa403d80a6276c04289b5135e270c04f809d08fe02fc4e78055137226f44df804b007a18bc5fc89c701f65282042c0852831026e21284f9106502164e989b5135e270c04d80a100f6273c04289bf0fbe27bc4d987351726271c29183531b5902164de89da80f726d4a1540798e8244f203bc16900e9014e05f89db137a26fc042805500ae27dc029898c80af2134066405593c619f49a640538bea26bc4e1807b00f201dc02b805300aa21bca8186c5129a3c6c40e89ef13c60e1c3a18c4f075921be4d789c3069e1d0410b89d684a7160c21740858bea26bc4e1897f00f601e403b80571276014c02a876b010a20641a9835d070e0d7c4e3862519da14244e9886f004e230c1299502810b1dac04f80a11a12279c4e4808513dd272603d807900ee015c02980550f2634aca8249bd936a026c04e8c5684a726bc02a825293770f1c7d949b990b613e406649a78e4614144d3498d93a61c8c4c6494d8e5225324dbcc1526390a4e429843517e60a4a4dad419072e26bc4e1839f07560e944e389bf139e07ac4d985a386921f7c4cd91a50bc621742d18465001e164445d49b3935e270c03289ef13a61cd44c649b1a22208dc8a949af93e61c9404f809b0752390a4a6c09f014225324d5c5830ecd269e04d80a10a45268683186a293370f0c2d8499987822f2a4cbc8251042104c3c48888932b1414081839d221a312c7e39391223e36ea4c9c7a318951ea63d49152829305140a4862f00a1263e2d8909b0b5d262e547877f1515261e2d18124930b1b1454c438b8fb204943eb838b001d25f62fa8a628ff726dc4bb8ae48c1f214442484df114e23221c5c6fb0dea21440f1858d003a1ff43fd88290d86183c1c549718e7e42ca4b2c5b31f961bea4aec5cf1b551b6e16c91bd0db52546278931c845f12941a6905d012a0244117494d8efe1fca36dc6db1f5512c62588ec8927301cc037867686d30da437549378b8e19fc3504935a15608fa498c4af0aad24a6340903e924f17bc68449258d96425a3e1c5c703cf1f0c0f3492396e609b4790833b0e82303248ec873110a22c443484af20a5246600c85b4922b10f409549139a562a6a487ca1114da498c54e490b814602547e544e399f61e6c94586f31f9613b42718095014616d2482c4c51e41219e077886692071bec274808a8b6b1d8c3b385b50ad51c463888db491f301cc8a948c591d6136a456caa119862a62325cd3721360bac32548958f8229f2447cac90f822b12438c435061a0df2435cf251e3d219e1c0823d17320dfa1ebc67d07ad217e34386891121211e2ab863c900b34dc21d8d37047a0e0c69b823d0cda1ebc30a86fa8fff191c69b8659105a08f42bf47758cfa393466d45c18cfe170435046518f92304a2d0c50518963ff44fd459fa6ce2a72245ca7d19de283a15dc2511a410ae65e9837e8497207ca9a88ad05764e4c7c98bed118a374c3f0881f003a0ae447c848b0b3e218c85894130ffe194443885ef104a2e543028607103a0b6c6198061115611f44789053095e077426d81fb04961dd44a885a10f9d1946328881f05764e4c24590b110c6167c47c801d05723e4c462882518460fdc42f888f16d604044338951041e32ba080c5f50d120404311465191f21ffc7c9848b2162207ca09801d05722fb46e987e1108e029432888708fff231403b807900f6219a328c2bb27261944611885e8ca303bc40f8dd3100a225442888ad10d6179424590b110c6167c7c9876b104a0fdc1c1820f168a09443df826f063e2042245c81f003a0ae424588951f262fb446286508917374c456886b0e86207c00e82b905764e4c3b585e510a232343ff880b0fae454c00788710bde308c42f8607018e209424583f708d20fb46de83828c9b0f1432648f9857621f49c948ad915a145c40f95352ae2)) (q (ReplayFast.packedGroup 6 0x24622f0c7430bc215222b6c04b078a15b43264129954204a454c47b78bb6151a329c7c11812549c75187ef0ca6029a36fcd4b10750c6e3288fe2848701cc1a382b71232090a175c04510f622420f7c413136906ee04a8091037504b642788330ed62ee409681ef08c2296c5618ac70f8200745558977166e2a7c2fa89aa83df137c2318ac3158e1b344c88663024a2af45678a91183e2a0465c85d909f630242a592f0825b2b0c366801d025a198c13b8b2318b20912096c84f0dbe2b0c56387c10d9a04b452283c129d628b2096c84f0dbe00745558ac30b2204b455e87af0cda070e3d08a90825b1dac36b8d430f6e0bac09681c303de0f1c18d41c396fe070c4244bb9909e38f45b98abd17722914548801d15562eee2f7907c9773213c6ae81931716161c5b98abd1c7a2a445d7ce0f153d2eb65098a9f19de2a025d3c5831bdd05ce0b98d5c8ebb206c3ae4551a7e613c404742a385460a842a84ba5941219f45054ba180c223c25ccc8fd1365247e444891f0f2126ae4d59526972f19ac69b882f264d08e63a0866d0f5e08e25c9c0ef1a6e20bc5c4431980e60c625c4c3c523a52e1e1798d368d831b0454e4b8181de497a46cc0ef25551bde27886f68107020c46c833296f7498c53a4b7981e2455c03a4b6584761d047764b59a5161bea5aac73d1dd92d4642788330cd62e125a4c1cf15ad1e9e51d90af14a11bde3d386f68437086c20a8c88968f08b44cc4b4395860e7c5204b3f8f9251ca59ec247134e52740554b3b8efa1dec4d94b37956a2a7c33e801d155504be705812f14592cce11a8fce964f07540e7931513652c8e427846101352c6e6c089c117652c6640c83a9052e0c8c6838890961f4be43124b0d97c208ec5b687b496173c8c434452ba72a03bc2959168960f50343b14b0590d22242581cc2514ed0b9e1738a96960313fc5034aff90da22c219acb2910c10b463358d37170a1ec4419427184e209cc168833495fb26fc4d94af990fa26d24cbc88d1365253667789fc8dfb1bf489186e49277253449d403d807a265a4cac03d13291fee01e87fa8db700f436d4af7807a420a57ac03d1c4524764a6803d1239217e4a6803d10bd1fa601e894d0fd11fd64a6803d0fe919464a6803d0ca1194e4a6803d0ca50c2e4a6803d0615121e01e894d090d154601e894d0aa1133601e894d0999058e01e894d02c513964a6803d09c902964a6803d0149050601e8140860300f41804507929a141a103c03d040d2bce4a6803d27cd006e01e801a82f7253401e817a89ef253401e84f688d700f44a6846a83bb253401e81dc873700f44a6839a95e3253401e9010802700f40094649807a1922574c03d267d0cfe01e833e845700f411540c3929a00f40614699929a1a62018c03d129a00c2069c03d129a034a0b6c03d02d92b9e01e91e695bb253456e43b9807a0ee2572c94d007a52ba571c94d1c950f2e01e83ca95bf00f45854adb807a52a256bc94d007a3d12569c94d18e52b4601e894d242527de4a6803d1ec127d601e894d2989106601e841893e700f44a6914693e300f44a68cd4866b253419a49ef807a25347a349ed929a00f472349eb929a00f475b49e7807a45da4f1c03d1805277e4a68e8c928b253401e894492c3253401e896092ab00f44a68954815325340544941807a25344a04323929a0c8a4edc03d129a3f7a4ebc03d1ef5270601e89c093a7253474749cf929a00f4761496d929a25b24e6c94d007a3b424e5c94d1bfd27264a6803d1c49001e4a6800690db253443649c7929a314a4e1c94d007a39c2434c94d10d126fe4a68b06937b253401e8ae29123253401e8890911b00f44a6888c90eb253401e8874910f253401e88868107253401e808290e700f44394889807a2222030c03d00c1221601e8884936b00f458649b3807a30ca4c0c03d130121864a68860935f253401e8d7c9357253401e8c1c934f00f459e49a380e651b24c3c24b10410f5e53383d714c5132e3da84ca922b1c9c5ed486f846a20843b5824b041226ac48c4769a156160c48c45638c5e158a311c03d129a141427245d588563fbc095458786b6296a2aec7690b6614ba275c01d086a213c48a447788ee2aea101c35b124d07968878240838f10d41e181c680bb01941e1801d09d6017421a8587038f213c4d1812b10660794254405d8baa13ac00e80650786045c1b2846d0a2e1574311897f10de071c225846308ca003c02e8a5114a6293c33e878e80bb253401e85930fc209dc28b835b1c0e0e3c90d90750ac2042412c888d1212080c02e81891341080e01e894d111a22644b680db0d46181c4d741c7807a253408b801d10de0fdc42987e1094612840e381df0682003c3eb88490cf61e3c10186a315122a8c4b380a492ff214c00e83c3083e2e2c23086791b5e077c00b80150cdf038c1bf4623803a11b4337862312fe1e3c20f8b8b08c205441f68491093e071c3518a891f6e2a8a248c309092125fe01e801d04ee0d94236875112fe257c5428607104a20840c58f7722ed25fe00e836508da26bc41288211eee261a311c03d04ee0f441ad886f0c461d444108f7108121e144d389af174625fa4d7ca870cfa2a224d3c03d134d188e01e83d110de0d6c13b820310423dc420487850c46269e4af8a8512ff018447889a68c47188c5d7803d0f0a) (ReplayFast.packedGroup 6 0x2a1a5ccc16712922ab20b3c167017e14ac51d88551076352c443458b90421dac3b08763104a0fdc1d6c3ef00ef0af415b83ad001e156c89c8076897f2e642aa4167954e1dbc05f852b1b3e059c1fb83ed053a123224dc58b093510de22e84be817f1184232846314a2003c6368949154e31e455492551446215454a844b0a5628ec3318d350cce1fdc21b80bf141131e62ee8c0698db14ac51d8ba399ae2ab24cdccc31559237684a8aac8b4731ec54a452b8b462aa442e852b077e2aac5d18a230e4a09446368c790cf6049454a87d9068223744cd8c7b94120abc6d34c799092050c3df8b9b154d31b622584611c0e29425f8c85d0bba178c00791a50a4e118c1a093769747168c554885d069214ac03d89870fa22e8c46e85dd09be12825d1caab0a56168c554885d013a29dc391807b154a1b141e083490fa248ac46e914e93071c9455544a186920f0425048dd87ee469441185e30ed648aa091c0c70245168e29585a3115330bc55345a38b462a943f08ba311ba29422d1ccc30a572ab44a4843510b62a9c2958b611a6a260c1e09255144514ae5568bdf155111d603d8a22877f207c5558397115211d42d18a8718da29945f88a23077e2824315852a97e322a423a85a3150e2aac1d58bf098e71984aad4c6d95560eec1de85b097e326c450445b1941226c451145a388ea22a41cb8aab074a0eac1d48a651412288c0f585b10b462aa22d8c5b111a3330c55245b191a22aac1d58a0911520e945328a510752288c23a8397174616c455348d191522aac5f888d1154a3544635c3a514c9234655588d1115211d45f88aab074a31b453281eb083e29dca2c84d525722aa25f8cbf1155511d6555847517e30ea4511447591522aac6358a8708ea2a9411d83a514ca209441083f70ed647745f886fa88eb2aac38b847498db2aac1d283ab14ca01945044475954631ac54388a912c631cc80588210efe1e24412839707ee104c23a8c6d00c2135448889a098e729946358a87155622a41cb882507ee31b426a8a7700ca2342636c6050c1a031c9578e9298d722a455583ab141203bc41283f724bd23461d58a08918f01942b6c62d0ad922a6555839f1475221e66b8a508b6330bc4128aa907ee0d242d84857a9c20c3a11fc365184608fc532834910ba4a5c24b85af001d170e08489c08833444415742659412444451141e788aa26f20d0d10b06ba0e320b0c18b083102be36280791549020e22683f915560ec423d835506e6061c0418e5b08f240ac61b896307ba329c0fc81a1015e0bdc4668161115e22c44608873110e08942e181e681072aa41fc835507a22aac1d88097089a020c6138c3706e6348462d902b08f2002c13280ad023222a213ccc77150d020e52883f915560ec41aa87e104f2215c551844d184e3c5496786832056020c23c485794a2335c556885715560ec43cb8aa718b61b3430d8e3084f309e452848a9821a0ccc46388a884f32aac1fc8365089a0d6c1d2846d0fc2258c54a8c371a4240ac23c820f048e07dc132800b063e288c199827911a22b745814c658da221a2630d0670c0209dc4b182d70826221420783f7041e1b74304937b14751b7626786dd127620725d1c01d1556258c54a835b07022e8c9678c5d88b2315e6e182970f8e2c621c0c01d07824fcc11d85510702131454382c51f31314e00e8aab0fc2258c46e8a65074a034c5438c53047626c4504816d0f560d3c53b4c53803a2aac4b18ba3052e1efc1ed915291bb118442a8d51083e418415e8491107620a43ed800e883721cc57b88dd1042106a628c10b071e31160d88c8e91c7116c44388e2977f128c13f84a4876718f42a78821076602da3d5c76b200e208c07890008ca720843c486c5016d193660481790aa6194a2eac81719d500ae5c2802b177d0ba63d5917b14b634cc336864d1a6e0ba417182ed0baa2b0c3668c45189716b49dc4c4594de11343d58f51148a31143df8c4b15024c743898bdb153d312e7a88a6f134a28b47248278988b203440885e70e8647b451645d58fa24562129cc7104a6406a0e6c42b025617545b6819304120732620c01d00c610ac638812b234e17545b683c5281930f67dd8a9083c34fec0f04ba3803a288a000c00500022e8a619c821104a21f416d8c2d8afa2bda613c455011211ea610c7e70ca2069623c81a50901307e6148a86983b11940a14c1784a2436260ac1db0901304e3c38c3d104522ee1d2835306e640aca508da9110a02b479d448588c611940078485213622ea607c3531f91234e2f28629260a04948a986c3068e078c4694c0d8a9e18f2605c3c71aa5301e9258d34980b205c91186050c0e12c426886d11799300e1a49454965f1c5c86b8ef116ad21ae43586170b1a19d40c98b2e9803290406b8a0e97ff21a44804bfb815a0e3a5fcc763201220425fac0db10da227a305c0250042182a5f9c55720a52e8e5d084da89733d0c5d184b91df92fc62628c6c97db02bc0c1815e97d71a8c0eb80a482df05bc1f74be789ae32125ecc87512212f5e2e8806112212f56a58888c96032c0453a46c18d822aca5e8c9bf11792f3606880d915f92f2e4468b3a97733a744e0410f88ca043a573cf4915cd26ae1d28a6c92330f0cab74659936a27da326c66d175505f63358d370cb210bc0be8c6e856b19ac69b8659056a))) (q (q (ReplayFast.packedGroup 6 0xfdc1ff8a3b06fa29941e183c1141254ec51141b795560e941d583a9073e29945048a23147610d41168918823f310c06c86ea817f072c07f812081430bc451d8303155a02842b38aa4814302fc0508be7152902fe2958aab01422a5405f8a65036e1f8422f84bb154a0bc41818aad047e1a744b1904d1a6a321463182c9099e26d444288b5113a1474511832f08fe1abc065811f128a09d228ec0a1152a318c0638303155a0bc451d8d350cce02fc532851d046e4a1c6e88c5b14a114ae55580a1152a02fc5328303155a0bc451d83bb077a288c504851d9a6a318c21d80c71711117e1788a3b0606159c55642f181422aac05f8a65036e2a541d882f1047e3124084904d06062ab43f0884d08be2a9425d878113e90bc60508aab017e29940db8a95076208fc1a9902b189204243fb8ead209a0c0c55682f10fc21a744b189b5116a076c23f94b115ae37dc426845f154a12ec58d44e5841e4082181caab014206dc4b185b6847f06dc1818aad11a206dc555871d047d099e0d68c44847f0c0c5568cbb06062ab40db823f017e29940508a9504ce32142628c2314761bec107823b14460dde19790208607213411f427f8e821bca133c3bf109a2ab211fcaab017e29941d280bf14ca09fc55682671a6a10b421d823e850b020c51d426784fe2ab40508a9508960bc469a8c63018e117c4198267154a0b9455383ed1c7e429c78b427f817e299454a882507ee104c20883ff081e11bc5288a3b014206dc2258c85185e318c55380c71af20fbc1f68077104213140db89630ed61dfc3c28aa5136a221447686f30df61d843899323041e1efc511826f0fe209d418180a90a3a11020dbcaa9036e28ec13f8a77155602844b18a9505e233b4282872309ca4be451186c5161a2a9213fcbdf155a214405f80a10c0214ac54a8939190a318c4128821098a031c1fb876b06fe0e0c437828517ee0f3c13f8376850b179435d8197050a01d42d58240836f02fc5328aa90106294446e80bf015f308c53240a1817e29940508a3b18da16d2050c0af154a2a1c0508aa90cc6266a057c0a11552159c556862714a22a545568c530d7902865438bdf036e2a940578a771556258c2d88a51152a14142728a230e7e08ec37b80a1169d16c65ef8627155906de55680bf14ca06dc55580af14ee1cbc428852b017e29944b18a950d8a3ca428287bf1a5e2c3c424833f08d2119c2c9800e83db010c06f41b7972a2942057ca87015e2aa43318aad0bca18a48a981b70fa21fe44c341b78a56214436180bf14ca21240db882503da103c51d80ef226e11cc40840af817e29940578a950ce629440419263134a16c451d46738f7e1f04553866322a62ab41ed88d0815f2aac31489630ce602bc5118297152919ce555871d017e29941d28d810a2e258c3838b450e12288c12c8a95295a142c19f881d06a60d7c51d89c1138e26c443c8a0900924f3464541998ce6066407884f5047d14ae3968a3b017e299429585b598462ab2295ca950b6a19ec2958b028b6b1cb451d8353155602fc53283a50b6a21440928a95108a21042f287b9144609443928d21221a29446a58aa70d9a50bc40e472d955602fc53283a50b6a0494422884117be2ab40dc872d150e0494528866122a6400c2dd472d824a0bd454a867b12c63d0c647810b0c920d742e141b9889a06e235ec8a91559189e05f8b9514c90e6e7a985051efa189c3e3839a8b6b02fc5328aa90b6a2ab46618aa510822e5452886bd22a630bc1ed8aa68d7b16d45438aad1556258c55485b7817e29940698a948b6b2aac05f8a6515522a5433d8963109a117c55284bb0d8a198c54382771e862dbc284822b13e62c24528849d154d06e61ad83ff1a42380c1ee8247037114ae331827688bf02fc5328567053608fe51d808314a102fe2958a3b15560e7c11f8aa915561c7405f87bf0a5628ec236896308be2a9436291df1766150c5538631152a067ca56850b06a651ec4d34543a8ea1c747ce876d18aa1d543f7827b205223fc2db453d92922dfa22fc0bf0a5628ec555823f155226445568a9508be1f6c3ee800f033e258c3df829714461c746c08353295a40e46cd853d14ee2f6c6b08505102e18841cd80c30f0a438229ec52b14762a542a1853d0c5218bc60f8a088a872644556852b147608fc554903912c601e45438c631eee2f3222fc991155a08fc4548aa8883750542da424395521c74555423f847e1cb45568cbb047f106c556823f14ee23dc2f2885d0a5628ec66b8a510a86117c8a983470842208440a873d0486092a2a1c23f11ce29da22fca87141209dc614441b847e29dc47b8a230bca217469a8347102a1c4c39e8aa50d8a220405f423f847e2aac552872f017e1f4420d423f95561c8c11f841b954e02fc3df8b39152908fe36b885d0fc202fc2958a3b08da258c3a68f870a862ab40f18cd714a2117c41283f7082e105420d84a51af215c43fe8347047e1bd21d6c3ad07d9059e2f2873d101502fe60380bf02ce2aa440486bd155a21742958a3b19ae2944424883b260a1ad494b43ad875a1d82603c6bd19762ab25ccc0770ec120261fb86bd1007209455646bd817e059c55493c110ba301c35e8bab1006365235ec85d20e2202435e4167817e059c55689b90a5628ec52883551732059c5568991152a3e4c63b8c6d8cc6) (ReplayFast.packedGroup 6 0x8a60048a3b14a20d5436681c6839b213c3cd8b73170a160c2768b58838f09dc40e41b7811a2ab4066c84f05a102360048a3b110e02841df8009147611b45518963152a0d4c0468d9b036e033408b8821104a1a8c3508415011215ec57a41b78bf217dc34186850c36269c88640cd952a17e42fb80a11546258c50485a30fee447c4ca825104ae269c56e91b31e0102360468aa908c20334543800914762084412876b07ee0d4c6958aa700321f441d640cd838e002451d80cd0c02258c412841504ee06da0e3c8210afa4752046caab01422a8c0048a3b011a2a1c0668d9b0e3a258c4108f77207226d44d98123036e36044e941b7903a181c36886cf1799048e3e389f6819b0da4412408d811a002451d80a12072366c3e38aa312c620843c28658811b02341318aab001228ec050871d08da2a8c0668ea12072366c555871d077e258c56f82f905f632fa066caab0e3a028455187ef00d21dac3bf8a77069e2a92046c3d114462aac0048a3b077e028438e846d1546258c1a9925504a2279410d838d07222a9c55281ad003226bc6c089c50d9e366c4f5876b0f0a221443480ab015a13a47a7400988da002455683bf036e07341e88123155208a49ca808d1446094450480a115462aac4b18a95055e08b414b80cd135d02361148123155207340048aad011a2a9c2a881c7133108b659683931032206c1ae835f0eba09642b089c08453048c55481cd07a200245568aab077e11b40508aa312c6330c5528d511446094454a8277056a0a5c6e88561135e0e4a091c1cd011a2a9c3e8846102462a540a1827712fe19ec6458a08824702345538019039a048c9d182291ad21e4c07881648453107c3b087630b52159403b808b15de48441bf41cd839a29441ad8009155a3dd4046896304522a1c13b882523aa208481a8407185908a60e68aa9152a214c528835b00122ab41df808d154e0064114910714120abc5968391089609442508a2284531f4421991a508622c546b4849b217d0736528835b00122ab455583bf011a2a9c4b18cc3154a2a541c08a2318ba2ca20e3c20f13b22a920b2c41f07060dfc1e082408247107c0468aa7086e35e48308aef057a01dc4f081651bdd00260508435011a2a9c0cc8aab1dbe213c543812b00122d84566817f03362a943b58da309ae133c5ab86c5041e405c1c289410782288a046c1b70e9a048c046817d930e2ab2046c4351556048c55280a1152a1d345518963038e2aa404687c3041e213c27588331a6e1ac432582e5055e0e5c1e085b9144629440be821306b617dc2fc822d071d071e0918aa501421b1c3a681cd14a20d6c40e91cd04ed048e0918aad045229441ad843501422a54427817706d620cc40286710f62066c0cb91dd10e208bc0e3839708962cb4504422982462ab4427806282471b5c0508a9506ca2a8c4b183bf005e048c1318d5114a20d6c7ba81f507aa22244618229047e1b54152826584ae081211fcf7503ea26cc1ad8add0509048e55583bf1446048c53b805d055e099444b823e84cb206c669423f9556048c53b805d01422a5455185610a5a34ac4b1835f1771048e51183bf152a048c11f826505e220641ad8a51056a1682178c0a115462a542b083bf005e11b44b183d5050a294415a8a090a5a0abc59685011f92238a15ac41f07864e541bf8c9b150d0a162b08f7503ea030a132c02f152a258c40d82770bee17e456e89c704ca4e545288f7503ea26ca132c0a1077e2a545518a09055e2cb40218fc91e323c044de423f86ba092436a82050722207415282848247288c1df8a9506ca083c0918265049207f41c8881d047e0a161578277272a2942132c2650dae258c695822715ba22f2132c77d28f1048e555835b14a2107c7e7838314120abc091423f952a2aac6e18a22845b271c4f741f58efa51820e6c859183607320dbcaab036e1c7455441b795561c5c39284751549066621a83e28323031c0778733141105f6553803314a105c6336817c803305c476f8a65003206445288083147620e4036419190721a420b8caad003205c4552819114a20afc91a84610fb629945a683db0ec6161403a876b0332208c57583f71a0628ea0c8c3bf155600642258cd706b628ec967838f046a10645114171877e2aac00c844b0d8a05c45288cd714762a541ad8dc3071e288c157822d222105c600c82bf246a1f6c5de4019955605c4552871703222ab4362801912c62a540db8e010f7e18c43e890fd0e0e52b40cf8aa90a162c7459e41b795562a540b88aa503222ab4362823f03ea258c528828506b6370c51d881d14462b74116911113ae28245549263028629920c8cedf14ca0ad451d8a9505e229440db819104122694931826483230ad451d82f114a205c45528a9503223b7c5328aab0d8a00644b188350a5e164c1ad8d21067e2072178c2bf215d0ad60c88edf14ca020c52888351c010646348806d14a20a1451d4171847e06445288285147605c411a8a95056a2ab417887ab1552050c5f08a65134a288a15ac79b05690bc60508aa3155a1eac37d84c509de33f453b42858106299476f8ba283230afc6bc93970322401c3b4417195561c4c4c1871702e2288c2698aa4847f210400c8e010aba08241428a95047e1d842d98c10850b294441b8edf00da0a14532423f8ed629445568823208a)) (q (ReplayFast.packedGroup 6 0x3a0430286a9099e271c05441638ed61e2c3c18aad155210ac638415388f6435c0ea80b995e21812057caab001231aa024c019150e020c02482771c3d020e0c581528093006454380050092045c4b180af099e020c4f189b302a6180c49286c515a5020e0048a6500322a1c555800500922ab41fb83fb05ae0b6c52880b9018e181c375881701062bec55440b99476497c35c8a22815f181430688170be6036c44f887305ae0b6c3734049822e2a1c0048a6512c6104420988210f12221444e80490c0a524c3064049822e002453288210822258c2098789110a22744d984cf0092000c06d8310809320843c489d3206a077430340198dae001451d80a10092006405780b901de058c1fb8383063209020b1c049100502e60248aad141220940048a6500922ab455580a115460efc0578a23000a18044b1841303ae43c46618c99283a1aa444280610b32227448881ed0ba502be0248aad077e1804555800514760284551800914ca258c38b86c51986311c410882520161e241fb8413110a26cc030889d08fa24445c08a0903ae326406f86a91342166428d83050f9e2eca00cc6d7009200640be40498d8a2aac0048a65074a001451d80af06ba0d6c1af8a510092112c1c380b91b0e34da05cc00914ca028455180c701de06d45044049947610ac55591cd1552002453286d709760284551896301722bec370820f1de22da465780c701de098c504822303ae049c45e88c3137e21fc2648048817310ac8e68aa9001229940508aa312c61e0c3b68aa71a6e138c07482b70b7616e44f082370b26058c51140af9556001451d91cd1552002453286d7097602845518963015e1db455380190172294469b82b7234616e422582370e6102e640e844d1a42316c05c82290dca12c40ff847f0fd61aa20ffc7810f060754593820707ca07fc4df422998b602e407d8d21089a180410781f7047e12ac4df822f040e08a40ea94b0847f022c1c18ec7018908be00385fe845302e42fb8add0216186c4e38207137a171ca0740af9556001451d91cd15520024532881d0dae12ec30080a11546258c57d86e1041e12c40578a51089a316c77881a1017226fc00388bd11d217fc111861b1ca602ce65a84d8815f002453280a115462da406380ef14121ccc54a4083845a08fc3638aa6800b02bc556800914ca2aac0508aa30762258c11486cd000a020c554871d0f821dcc3b6877119720d4c69584b71d3a49546c0822f017202cc624837308aa103423789cb0fe108be4df88bd136608942068c8881070024532808314a20d4c11f400586a61b340048a6515560284551808314a20ec44b1823f15521c7469587c1055a08bc2e685c7000a02cc1b98c09006a103425f423f952a45fc13c422f8d9a1c743e082ad0b9a171c604875719722c2425a855503fe2ffa114c0af155a00245328aab01422a8c0418a510762258c5538229045a2aa438e8b3f045e112c233846909fa27842c98353189241ec8158257047e094c40e833f1529094e3678701137e1fb42e689b2847f1c7405c8105103a272c38087ec845f02840048a6515562a8c0418a51015e2ab4553822d15521c741148b3f12c6094c157822f0816103411f879b154a1b1437086e304f60d9c40e84b1056a17e454a42b58d8a1b8c10c86e1099a27d44df8007137a17fc4d98685196908be1a982af1556002453283b1010629441168aa90e3a0dcc16882b5150e03444fa8aa50f3608ba15ac00914ca020c15a8a5085a300245328aab010629441d88c43150e0ad61f682b71a6d0abe0048a6501062944271863084a702840048a6515562a8c0418a51015e2ab4553822d15521c7411483b1167e258c1fb842f0ae2094c3df8631190e1cd43f687ef033e171c1968ad7137a226c4758c8906a636041128c430d8a1b8425884d884a70024532808314a210bc58b81bc845b1f443ca825284532a9c0578aad001229940418a510ed608a455487d104a508a60048a6515560284551808314a20ec44b1871d045208b4225846708d236a427e847908f6435c4f083270fce073c2c983531b0231244de89cf06e602b474f422d84522aac0048a6507621c745538aad12c60abc15a87bf0c62067c116881906ae0d6468f870713822a52116c00914ca2aac0418a51155a10bc2b8842d0762258c1b8822d1a6e2a1a116c2d9188626cc48f86c5043208b215acaad154e0abc1a982b5105e212215ac22915560284551800914ca0ec41b882d906e6020c5288aad085e15c44b1867b152a3a6c7798e81110a247c10c8868855f1dac117876b16490a163d1862484531dac5538aad07ee08a44198835047f0fdc117c00914ca020c52883ed0ec20024532808314a235e42c18077213d08a60048a65081a102c1fb8aab07622a9c556808314a2112c1a98c491e2a08a2116c9d3103908a6233846913c2164c0508aa3001229944b18229136a26f40d781cf187e1fac35242298f022a9441c8b72838f1f444258849102216b424d85e6836f0d6443440af801202ba046c7090e1e1b3c2864009811a2ab45918009147629441aa81b7154a1b140e38229154e023476f8aac845306dc55282290d8a2aac0468aad001228ec2368c1b15521f042a14229836e2a943628009147629441aa81c6836f06dc0468aad109e08a4553879b16e62e142c1858d16b1) (ReplayFast.packedGroup 6 0x20ec0a186b70682129484d86ad260900663e8801d0f260bec3b0801910a2019c4b880a3028620ec2d98695260a3f2c5f88d9881471f4400c885100ce028c3c9876102ce4a84422860f24e9019e00c88510fa21e4c3b082fb003a475c2ee8fcb00ce4fac00784692541019e00c88510fa21e4c17d91d70bba1d8400e85e30ad6059c1518849107619ec35a86b30d2a0ac408a81dd041a1cfc162805100ce2a7c5488c63175a031c0a34067858a4ebc84e8c2526ad006603380a305f60af43e887930ec20064234800f0b5220e48eb401980ce0bec3e8879322261d8403b80191e7a1bec39f828d07de160c801401980ce028c00c822d05f61f443c991130ec201dc00e80051952160420d83ef01c20fdc06280fb104a0abc55b40a385f61f443c991130ec201dc00e846110a625c45c58143051a259200cc067045a0dac3e887930ec2152c36b801d000a1d343f091a100320b1431e8be30ea238541eb8c330c09006617d87d10f26019c889876100ee08b400e8ce3003218dc41c81b507de21ac2c0900280cf019c194836b0fa21e4c3b082fb003a001408a873d0e7e3c440a280a30df6160493a82c10286214c7da9211089637e403a8dfb20ea17d43858ba50fee1252160c7d10f261d8400e82fb022a1cf439f806706d600148d081c7a13a456c0a6cce726ad05163e887930ec2007417d81150e7a3c4403386370a96001404a831306124c147e581c7058e06d41c78380822b1e4c08a40678fa21e4c3b082fb003a019c39e81158dea242c79e40678fa21e4c3b082fb1e22019c3e887930ec23c4419482fb0e7e01441d6814310a64c1460e8fb52422204405182c1091e1bec08a814d24ea184c0a243ad8fa21e4c3b08f110a960bec8eb884b075a0074002863d0bea53721d6c01d000a1d441c7c3d726962e5470c43298fa21e4c3b082fb003a16cc0dd8fcb06510e0600e80050f1e18f42f7872b172a2a4a1b5c7d10f260d9e3b0854b06050cfe61991d486372a0400e800506332a7c188cb371a010c0e00e8005153e17d459b863c85f71e4c94242f9803a00147db8a9285e303a458d42d797321d8a169c1ad135d0b4642a883a856b1f3c43a892c855f336c55042a390a21b7a13dc7d9001d09e65c08cae84ef0074002425383aa2d22104c75705461d52083c209020d091e6c0864c84870d4c571424194c63384500423f93f63384510422f8d421a8c2e78528845312bc28a41ff953233c453d41dd8ec22b842af8dcd00e906d66e785910379064608980c480d7288453a806b153905f61aa815b07bd05ee2a9854f15f9058e1078f2082a70ec481e41278f8a51ca05cc32f0e3a347c24081a503aa272c18d40b18b9e0ab2057c9b5219102864468e5880931a8431085970fe900663c9876319c61d8478891d6801302c45fd40058172001451d800914ca02845518a950322001451d8019154a012455680b9152a2f4c0048aab12c60dfc1c1823b144602bc1e740b980922ab41df800514760064552800914ca258c543887d104a20841fb84110622031c1bf838304760f3c08b82770c0a15f44d98885113a036c05880ad13b6256454a40af8c4629dc031c62d1e0d01260028a3b00322a940248a5100c63fe42b883f715560284551800914ca258c1d2835b089a316c1ee83df08f611e416580b5164d018e0318a0903a2288c00489a514c9018e6728aa915560284551800914ca258c1de81d700c6288c11d838306a2031c553844d1a42316c09380bf296211fc12380fd00820c7c12182950e8229dc12b817b1971018e0048a6501422a8c2268f6a8093001451d8019154a018c4258aa9014200242158a6515562b540248a0903a2288c197873709ca10ac1c180eb0f5e15fa041c73704e9012655580a1001200645528005147610ac3ff8a8714ca2a8c56a806310962aa41e8881f12c6045c0eb808300920b4c23f844b07de03d45b48cdd06fd020e0048a6501422a8c0eb811715562b5423d89ad0896288c1f7823b2a0d01260eb94b10d5213fc2e385cd13c6062c30686eb017e12c446289bc8033020c00c8a8715560284551800914ca012450481d7077a001451d8963155a21f48788cc3104a208405c80611222268463084d50e5e3b32041caab01422a8c0048a65009228240eb83bd000a28ec04183f7085611ec2268a5081072aac38b881f00322aac0508aa3001229940248a0903ae0ef40028a3b12c602bc3b580b9220631c455486a90fd6120423f85070106278a057c019150e2aac0508aa3001229940248a0903ae0ef40028a3b015e2aa45ab820f0706031c09086070bda326487081af0d1a246c59f88748257205c81940af8142212c638812b0f2a2db4553820f198101260508019000a28ec02480af02a620ac556816314a210ac0be81b5078a288c0ee8aa903db212c62041dd95560284551800914ca258c1978c871a3239d424081a5060e112c0ea87a713960a7410e82dc836b2a1c1bf837d018e083c64086e282fb0e5c4b4416392c62aac0508aa30012299400c8a87009202bc0a983a506b6113462d847b08f20f7c1ee81a103aa02d416588cd18d22c9a0a9c717155502be36280ae81731dac2b887890f022ab45548ff918e102be00c8277015e00640508aa3001229945438049000a28ec4b1881d06b6405c1ae8a5102a6114c0b180b903aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143a690b103ba2f241e891130156064455b8abf15421d4498386a30d8a17d431e863f0dca0754114419188da20844128c23247e28e451e8f830321037e00e80050032019c0a2813f0c02051c3e887e1054606f41588c2301bd0ac61548aa0837b06f455a42a3841a00740028067028a04fc0a387d10546012c31687610e860ac42c085e0856315ac89d87b68547063c6118a39147a339c51a420d803a001400c8067028a04fc0a387d1041a0a8c4638b8107ee20940c7d299031d0a8e00e80050fa2019c0a28019027e051c3f0820d05460d9430080de855f27044d3845307250aa600e80050bea1d44a6340df81be2adc3a893d081bf1d3406f8967155e2a5c50587170d8a17d44128b951042104c2088a530f1226cc5b78101222622ac47e847d0156057c08985570c85037e154895f153226145038717077a075c64c8825283a1a0433f8413082222144d986a9113a223405780df0a360c12154c67d1932250c3298a0c85472ad454f81bd156a231c6738a80841b00740028601041a2ad45658abd153e2cdc516897704f2419c8058e810546142467f42a3910a23b42fa8945184a136477d42798bea3ba431f41138a12044ca56420da1622f2400e8005041a2adc55f8aa10ea228bc35186c50bea33fc5b78cdb22c61a841dd81d50c7a18fc28480b50ae62552106c46d003a001441283f704f20834889808b266d0836236934b071e083213ccb0704f10a3638b881d1e2a277c12b8d811a5e16943e7422d8bfa17bc1a98c890432277c46a911d03aa075c571420d993228545ca89fe83bb11b46b28a5d157e28bc7048a46837b284c59b8c98837320747a48b290bfa26fc8134147828e019c6b4817f0ed6051409f8019003a0014410897b156e2afc550875122da17d41d286c50e2e2c3c5ab881d0a1207ec1af89bf19b632d41c38b2f1365063e55b8cff1541051e0a2943e827f051409f8acb1976051409f87d100ce0d9a0a2c7d10f2a31c40a281bd170905160a2822d0fa2067421f41458f2a212c3e88833037a3fe209fc0190e9a1f840a18a6914e204fc38b86c512a60074002925306a620944108417082a1e244d98885103a11f44ef82571b022ec42d28d070f9d04fe0c7814300ce0064534813f07a229c44a983d7028d050e0c7813f07a200643e887e108c205140a1867b0372291c4a58a3f028f208469e81468373380400e8005037217d42c58aa0837336fc83e8abf1532208469e925d0c7a15dc6128b6b015e1a820dac82103231e2405b418f827e0064033801d000a2abc5338a970bea1b140a29401147905163e893a308c2380400c8b8b02ca0b5c0c78d68827f0064033801d000a051454b8aaf027e294a0a2c019003a00140a2894f14ba293c52a85f50cfa1b1440e88211a7a0d4c0a3c8250f12279a0a2c019003a00143a687e1028a206c2fa85fd0bf6257c5508a990e2e20847ba88250f120b6c4d989b5111611f44df82571b022ec42d289ef0f9e0e54703807d075604320a2c019003a00140a381450cfa0d6c70d41479e3a2afa0a2c7d1003a001431f85d5104a0f6440e4113860a1f3a049ce4f14c5019e00c87d1003a00140338093054605143e8801910a2019c0898093054620ec0da814714ba11341d28191057617943dc8a2e828f051c0dac7d100322144033811301260a8c41d8a5b089a06441679342828f1f4400c809305461d34428883b05ea007400287e1074a06e44a78a4f14aa17d43628717028e17943dc8a1904a22d1408d8d2f0b4a1f3c01e892a822721443cb40c38d921b2c06140938896006400e80050126144408987d100322144033844b012614443cb81910bca06d4389871710262afc52a8a69063e0e9470141b58fa2006442880670896024c28887970322179400e8005036a253c52e8a4f149229542fa86c510fa20741ae835f1042402c3b587891366202c4df87430a12286497c8c16836b21440338797256a006442880670f2e007400285f506b62e441ad8b951a122afa0c8c01d000a044cab881b5149e29242fa8190836b55c495a85f5027e29a40c8c3a5028e20644c286c512d6055e5b58ae6828f051c46d8c591495051e22b881c828b29245348a63027f0d6c68541138b0e2a7c6858abc81c3468409f8a6e814714c454f40938fa2019c428869318ea4e8c84a85dd0b26024c00c801d000a454c16280e10336065c0c9819d0d8613d408987610b7a1dac0518bf70a1e0642051c19d033618d4051925f2821028e05195711ea249645e4811586a62b9c70d41138bba1a4c428806718ea42543e893a322a603840c9819d07e613d40cd80950126006400e80050fc215943af80c51022202c5fc80fb02261c4c3a18283218a045c5e494f7014a0aa2070c7d1003a2e9c33b406790a20454033919311a5019e42880670fa2211426f8115280a03842ee8461089600641628157028a051c2eb84331ad1055e2c38d091579051e22590b11bf24c3c30380c7028a051c241837f041e30d4908414794aa28347898a26828b3c5c684952e822b038403384df0bba1f44428884508c200643a4880b1026055c6b48489091e25d4361915303363c5c09782c50c6a052407d8b31103a1c0c312898481c3019c26f85dd10a2211404e8349119235a43cc81e90d8612148a98c030c69028e5408a911a4a2af2033c8510fa2) (ReplayFast.packedGroup 6 0x28d4139c62900f103b60208a3d01da290413b884d0536198c51b85ef0f7503b64268299053628c40158a331cda34d417689a51246285a024c041147a1efc6748049109a1e6c69a8f3916e5026e0158f508093291c0248a430f921f1c0158a33129609dc51c8689137a20843c3878515f1012651c8049008228f404d862f0c5227f46508a368137012467487bf013632ec072409b8ec6026c51b8f6d013b1bcc37d87411351026e27780791b31012651a82771a0228e200fc5cf1fc61fc4193801f0a060124340889110f61aa412981d71ebe515a00fc5cf05aa3f8c291851f1ebe007c354408384a61aa2024c5cf0d4e39ec129404184ee010451a8ce7147101060158a450d3a3d445198a4300ce252c13b809d008203b404d8a17065e28e424a85f504e6020c67f824f0e0a321c16c8048813709dc04d802b1466012c3a089fd03ae1a7451c849519fe49e4353409d813a03b60158a330d3a145c36b82771472125467f850901da18b464c89fc81db28e42fa869d092a28dc31990591dfa181474080ed022e0c7e77988a0813b09dc04d869d1472125467f84fb1cd2150204dc4c509de3d6451b402b813628f4236894b04ee28e424a8ce119b60274521802b148e208469e882505b6274204eca39013628f413b8cdb021233842fa849512960064520809d112e291c60d8b23146e28c478b8c631e5a3a1c5fa409d947a252c51c84950765026e522831f0136027429b87df025d0c7e522831f0a6e027218fd08510aa026c2ee8485180604bc04e409b94860c7c13b8a390bea0274522809b024a14dc4a58461210a3c5c19e8a35103a1b3c235433d8bb218bc86a409d867a2154522894b013a285c2318f1708c228e414b83e90f7e179441d84f92609118e13b80191482399451c433d84ee28e44a58a43063e112c23090851e2e164c573409d9472027451a82770bea0cf43ef894c867b09dc00c834910aa11848428f170fae177472788130e7e172204dc12f10aa118c19e8474805700ac04d82a396463c5a04dca3f0fc20a8c4a5827708ee28f404d8a41249217246f0881d0bde33a474e8b09189a360402c864c8137213c13b8e3d146e3e0c5a9402b8056213c13b80cd146e17bc30284c5013611945208b730f363c845c284250b064a2a04dc09b1e2d119613b80cd1f7628da015c27708c2421478b8489019a28dc2f792ef08ca213c5b98631005512264278a3f091238f41628d08891309dc2e4881d090717d451c44778fc2252c13b831f132211841518f83147e25245188f17148249246748e87103a1d5c5848b571b0217f41508bd122450c7e3f0831f1322120c51c82a31f0611dc93d894919d10c7e51c87e1148e2154244847710921efc033848f0c622f4c0f18a4710aa128c1638bbf063e0a2c3f7876b0efe1bd451f448f8fc247c2244c855148a252c50b848910921efc14b4489942e04bc0928a4512964954128829714821efc3e38d4b146241046e1810b82162c62241c277147217d442a88490a7a18c44dc847d8f76290223bc12504ee17d433d833d08ee0f1c6b64477824a118c42a82770bea19ec25381eb1ad911d61cb902f0a6d0ece2fa83b287430e941d08a2c88df1fbc2bd87f08187205c06144678cfa12e202cc05b00b1117e07092cc828b0514418444581c23f520c8c81b032110fe40c875c85af444c16b44319362231a0bbc84f02ed10be31c8674885b18e433b441b8c7219c200ac6390029005e31c8016883318e42b7440d8c7215aa002c6570009101e32d800487ff197c00243f58cba00121f1c64f0009030e40c80c287b7008448e41418d8a1bf202cc05902810efe5b88ada806300c41b943bb851a1afa19ac81906690eb623b8ac680ab18b402a438b93220e2a0a3c14724e50e8e4258c4a8733042c2e1439590ba263a1c9c3b10e290e1e6b98aca87034bf454f436b8e7e11121b3c5790f1902fe1d180be867f00845e643298e763a92189c5630a7d0c260128af08047008c57442fb80e6553217cc39921e90b3e01186da813b214c04e42c790aa20a20bbc43502ed0afe31583f480ef0afc03b42c193562b1a15dc99f153d0ac63cf932e8553124c54842a3963e2912146c533156908a62a28ab4841b449c56141dda5da2af20ded3df152106d69d48a5a828f472c55a4145a33e2b0a09fcdbf12ed037e5e0897680cf2b64522401d9c1628b200cc74d0fc21f4400c8067028a04fc0a380df037a0774162801d000a1f845f481b5156e2a84549818f05521d0c02581f0836b08345448a851b2206d4545420d841a2abc54b87170d8a2094642881d07fe104c20884cf09ae26cc5b788ab11fa155c0c8420d97d638e433f8b2b104a1814209841109ae02940578ccc83bb007400287e1156a2b2c59b8a9112ee2faa0dec367003a00148588bc9037a2adc55f8aa10ea22a4c17c8a2f125233fc5b58be71d023ba41dd850912a906f68588bc90e9a06f419f8a8a837b42c4412841108262f245ca8821058a1e2436289b3103a22ac79381918c7a190c0d58fda81bf051c0a28067027e00643e887e101be12ac3b0854b06ce0074002819115421d440de4191832200740028e39153206f62fa863c83230074002874d0e2e1b14412841308222f24410803d0f1224ac44283a512760a3206fc147028a019c09f80190fa2083406f92df003a)) (q (ReplayFast.packedGroup 6 0x2bbc20f897f20c203d45d68d031b0e34e40b340bb945a0d4c522876b01761b345cd89150e262a04a7085e5061d04461f18110873b0e74509441d8daa0cfa1f1c47d0ed6026c23183e3083a29bc228848314b62f84098448384ee2a7c2fa8bad01de454c330922e88fb026c1f1866325c111de13b835308eb399454f441d883a026a1f1c46301360f8c02c899115950f8e04d88f907c61dac2318475013611dc37d82ed22a511de42e8477142631cc60186fb148a28b41078e6316b911de30b80c716f229141a9839d1e9d0f8e2288a81013618ac54f8a1319de17d41f1447588c6026c42e876b08ea229c46482c708ee003c37787d9101911de42e88c9058e46a4007838b094a212435a930488eb026c23184f10cc62b2c8c191a525b511962fa8cee88c7118c04d445181361144231c6632a69114604d80ed083b01643318aca8137026c56186cd07fe09da203c5ef0c7a3edc2a984db03062e821ffce4f153d0fa6671873f0692254437943e586fe33741c142e990960ba467243e1987a2b0a1edc4e90de50f4e6118a6e85ff0ffc17f42b386fe0df407a82a681770d4c1288a4517c228b204dc09b14de2ad459b827710362b0c31f863d1d0224a42a98587017625dc1e8815f127622ba12fc7730ee226ca04dc58716460d4c522809b159625fc02c409b8ed6026c55e858706a6291412f8805159601641598a1306c22ad2159c005080e01d411e91e90566240c943436199c22a7a12fc09b157a161c1a98a451aa228b43b5825f159644941a5cac706674954561425f903e097a17fc3f500e90b2e00b801501c50a9e1f9834b020d0a866958ac284cb20cc1fa8b8484a71b1c152821904c907ee0ea81cf132d026e36b809b2a6a212c0fd8a9118360ba460c41fb8dae2b0ca9a809b153e09dc2f781fb20fa29120fdc2770bea212c3bc87770d8e2cdc4bb876b239a20cc548842b14b607ec2a9863c840314247a141fb903a3edc1b089ec828328443608c990c39041654e8a9b0ede2a8204dcac3158e1db455e408395361db454c405995861dbc56340498b9e020c8b34041948a010451f87170092006452180590f8e08045d94059820a206c05e8a3d009200645218041147e29140158a330136016440f874d0e2e3e0c4a582770282094c57d90290dc21fcc2bc82a108fe120461c81fa854315e40e7869f137a18f445f893084a7050408280bd147a012400c8a43008228fc522802b1466026c02c881f0e2e3e0c4a582770f021e0c12981d5136a222446f81cf03aa206c4de86511a3e1fc420e869f2259094e02480191486010451f87830f0204140158a330136016440f894b08fe12040fdc44b07a628c44f191a303161bac69b8a368283041405e8a3d009200645218041147e29140158a330e2e3e0c4a58277065a0c9c0fd87810fce1fac12991df17660a8444888c106be269c2568140854302f451e82770d021a9a0fdc32f064e0cb451e8a4515f607ec11188bd12522232059c65111d602cc8b687e50d41033e38b90590c0a133c494850d039223ec47980cf10ea081c81442018a1628e2082c0411f0604120e4c50d11ea23ec4e3825510e906e640e85fd0bde3d2438b838d04ae26fc47481a716ae1b943c0820709b2075482141a7871a095c77881b8817b01047c180bd1e2e041640e848304ed02f602c884d093a012202cc041147e012400c8a431986291a024c0410092261c523404984ee00ac51980410136016442587e11482291451f87171296012440d85ef146e45fc60c8a3107ee002c22689a51a42095c1ee847913be0a8446a8332809301245228041147e1c5c04d8277005628cc02c81a714823e0c4a58d2b017a1f2c3e689bd111a224448481c91bc21b8c0828a3122fe1b7451b41c98eee1de478b894b136a1f840158a33212a28f40ea89a0817b29140208a3f0e2e026c52082771a5601240158a3300b21f840d38f831296477c5d980bd0eee1de40828a31212a28e451e84951d023bf428580ae820b0f4478b40bd8402378437181790eae12b417f82cd137a228c4e38363054d0126020809b04ee00ac5198059009242544948a3c80b329045228a3f0e2e3e0c4a58a4319d253cc8ef8afb03ee40a402c893d169605e464382230aa622f4449888d137e0a9c0ad84510bfa0d7c00481050179069e13b8a45008228fc38b8f831472019e2fa88da809300ac0208a3f009228cc518845104ee056c520894b00ce0fec1fe847d103617bc2fe83e5146e0a94331817b147a1a04320406788a2056c1f083df08f211ec16582a510360d8c0e481a702f61912024ca410a76291a020c02b00820124033911880171b3400591d887471b343e58b7681db199426e406780ce28c40158a3319ca34cc33489a506d6285a033ca450056006452086cd04ee019c42587a519ca34cc0ce807508362c8417683a316aa28d45cb85e70e461cfc40887bf24f5019e01591188093010400c8a410d9a019c52380490ed61dec3be80ed146e006452086cd04ee291451c8ce30bea28d416ac72311b503b61e882770bde28e463b8c850c0e0d7c1ae940b07b5019e3f086d7212a45fc51e8a37147212547a1850b0a0a321428483670d4101264108a46808303b45238049008228f4522802b1466290c033894b05aa28dc0698a3885ab09dc51c8a45129652b414b846b142e) (ReplayFast.packedGroup 6 0x2abc6868a96832b09dc331819506322a0217dcead021202cc17842e78f0230c20cac66304ee06545318a5f07ae34020cac2e7032a29ec1cd8a98832b013c331917f1ea2065417382fb00822f241c6439b9a0209da1c6c38d14ea2a7473d8bc507260d4c24b8f1503f50e366868276863b07545f742fb84ee2a5c6808a7885cf013c331917f032a0f4402082770d820b9c33e86810cfe257c53a8a990726261400f865121461f24451889105560d4c7a4881d0bfa277c4d38ba885cf198c8bf819504ee2abc54b8a790bea141467686c525f10b7e31d8ca6848f1b1c224404fa336013a120c2770cfa253c52c839b149508de1ad934084632abc52980331561021e1208a6680db4c0452c404f894e013c043806d01de18b41c18b810cc634dc118861709c209dc14a915b26ae031666d80fb018a05445e141b98bd2331c3ed876480db201469b806d046d06864ff8ce1149d029e36280a680db021c33188051a6e09dc03684a706ca031c8e6829517c6117c17382e1088a1b14120817186b6029e22681b8810f013c03684a704ee47344028663010e03bc31688c718be083c69b82c904623e4c30b84c509c202ac1fa825d0dca25ac5348ab915322aec51392390bea2f0c33e826f063a18f4124817a810f029c043414199fe32e454d40a78cc634dc16480c7100a473413b804f0a2e129c3008f93159e2f8c22f838d04820bec0a086e30dc205c410780a704c632ba0b8c2e1167e1f0412340a79a6e0b2407891cd0c0205c4053808a82831db40a040a784ee0d9437186e105be112c23481a1002e088c1f988c3053a23bc053875a85bf42bc1f7829d02a20b7a1c6ca67152e282c5598e4f017e37641af82f085f7283c3998a9a85bf2f0c54d90a30ead09864d3838c809f129c8e686631a6e013c077849b04ee098484e8cb126ae33c48ad42619a6e098414ac4e30c620f9a130c805239a013c0778d37093619ac33185eb032a19b413b84a704c20a54658935719e2427214ad28705f6361c7c990a7041e1444234883d107e005c1cf85bd09f633fc54d8a9918fa2a72130cab1155e187436384ab0dc5013e0278087900a08dc69b404fa39a198c0278277010e0b84173822f0cfa2c041eb4087a39a20143368d3704ee05c42dd8087011632bc3a28261052a0b7c1f990af096f11a400b4237870608c411b4489934e34ba11bc383046e4cda21dca7b19ce2a621b0ca5926020d6c0d342ad8a320ab2170c90f14b101b633191cd087601b44028abd06c234dc336882f172628b412e8c5f05c21b142448b44895b339c13b443b8cc6473402b8805157a29bc55a8d3708760d84077849b04ba12b43168c5f0c2e083c37444ad958e28b4197825d104e2a021b0cab504ee0d8450944ab841e317a253c0e1074203bc69b849b88762e221d0c3a1275e29ba24bc6c50f8e2dda0d8c1b121e5121600480dc88331fd41ffc6811379079e22981e687630ec427e88ba845719f411543f595622abc62a8ab2873f160c20c439d83f61aa2177c73f05dd0db68c8808a85af0b5c57741bd837a09da13fd401148906f60978f51037a12145228353073e0e741a4801910a6043c13d873f1e620ffa0eec057104106f613f848503ba09dc56581bd148a0db482c419b84ee012c0f5862f0fc642ec0cd842d0d2a177c86a41dd83ba0e74097862d00f2121424d827f84fe3d4424284ba8607082ca51427f890a04bc1cf81dd148a0d4c33583f50b1a06f42f78d0904fe2af20eec1dd1ea22c8c13b848503ba0e7c7a88b51037a2a042f78a4506a62cac55e812d170a160c2c68b59187a2d0a168ca9f08c20b4425184a70f7e460c5ed858d0d8a2af418182830df507762428acb158e125c0ee877f0929125e24b8f51090a2a04563839f073a04bc1cb871f095619545a144ab88c212ac25681eb10aa129c25182831b06460a256c27715022b1c55a8cf1153d12ae13b8a81158e2a7c168863103be0c0c6788ab48607118442a84a325e6460a168cb1308c21d842a582d10605125e24291ba873f12dc097839f1ea20e7424b84ab095912de097839d092e3d44a1f84ab86922eac42c84aa873b14dc1ce8a44892f121452284971ea209dc25b8b430f6612e4548866b09772e1409644b986a6180461e44b7890a3d4424b8277148a0d4c0ee84b71dbe249c0de44b7890a125c24dcac7215a077224bc76b1ea2126c020839f092e10e63d78439025912b665d8a46895710e4605449b8f4a1dac24bc041073e12564108aca84f7214c1a490b30b5e09ea249c42122a512263df915888ef31fc8b68219044240a432643b59a760b6c44242398e421c74516401d86ca0ed400e40858472021413b804108ee12242fa810510411226244804109060d4c6958a9b141e040c247c285103912260208483073a12161cf804089071d0437c447d9cca293a23bc27715422b14231c5f52735097e4df825e88a32f842f2873d10ad10761f68a5a862b425c569430f90a221220f1c341062a2042088c017018102ee07a9487125d026e369841c80af09dc088809b0ed602ec02b8aca82cf1cfc42e834903c62ed424b40bb95860164125809b0ed6214454f80bb0f7e059c540830f145a2f841f1c47714890c3e2828e650e4e10fa05dc11100b2026c4288a9f07c62a4412585ef15861dac61e8353148a2f8405d885108c2))) (q (q (ReplayFast.packedGroup 6 0x224417d881c856b169c15a41d583aa0ff423d42fb9036245c49d42e98bde0ba2176c8d70ba50bae40e843f202e225c5dc42e98c0e2fb47db42e78ef23bc437142df82064362064c79b16e606743b1876105c6032209fc13f12950b667408f3313650a36215883284eb0d541fc8faf186d086626884c70431099e267886913da217c7db425f8bde3bd2111c767081a0bb419d416b951a1b1c545411d8bde00ca049c5530ff500d6197805f044600d47d08fe308de053486b85d1089e2f6202fc7c916d61c741978223006a2234459890902d6017c1fd809309020b640ed8275038a0474382802882d726cc121816b0dfd090e8278bd68263296c013813084830d4c99e8f490da221a408482848467165c2cc8f4284470ff4825848084330c544d9403584ce00d423f414d88de0532104c7f31a320cb411141f788562da41be83c5001902e648480b883830e9469041a395ae081c3f7414d97ae1fc20a2c5ef015e0c0434c847b030e181a05cc207012502be2f78e1e8127174456b87f2809f08ec3a540358d12068c647402d92762242006d48701ea3f9a005c04f0cc6024c0058a6f05d20034277802d158e015c5618085256628b2006c00b0cc60c6a005c093009e0034277800b005b1e6c736809d2705002e0058093001a07045368a6b010a4f1a006c6630016299c13b8a5f19ce298a005c04f00823d44049802d001613bc0e0800d0f363c841a78447041e30dc52c83771431007e52b921f14310036049804f0cc63d4413b8041005a002c0e080af003e021427786d724ca05341aa83f9186e0dcc06386170c5a051474387c10e3a2c243668d2b006a00342fe80b8829b295c5278a1908fa1f0438e831d25660d5c1ac94ad04bd02be5608a5906aa0904695401fa8fa2ac469585f5152d002e016804f00823d44049800b003e02bc0a6871d24ca006413b87bd07f230dc22181b906e6083c67d8f210e961314131820903ee29d2104c5cf0a4a147c28184ff05d50536020827706aa292c673947e815f007c00580190299007e0058019005a013c13b866328fa29e45598f4912ce11ac54b400b805a013c02086631ea2002c05792650fc209dc9b7835507f2110c0dc8373003e07de33e85f519fe3bcc40e86d11381007e38e8a7504ee12b400f87c11535053653f84ad153902be02780410cc63d44016800b04ee024c3008f17015e33943d28b970e7e053484e400b808209dc7a8896728fa294c53c828d15620fe4366881d1e9217f461b84430746002c4de89c703ee08ca057c97314b22b0453f806d07f2090c1d882df1cf500b60498647005a0864049917f0412021428b83d1009e010413b8f510dae207c69b82c9015e2a6c15dc2bb04f3428c6da40af8cfa17d418e916316d61a8405785cd04f225bc5149505123e1f247d042798cfa1a842e6871d19fe14245b59163063a1b341738279128e0f2a057c9731582303405742e7865e1cdc33e8cdb063a2fbc5e186a1193206042e688ab077d09062fa8a9c8433024c8bf8209010a198c5598dd915624874512420981260864104917f04ee09044ab8a7f14fa24cc44a86cd006a29d433e831d16d652b48b186a104f217341e542418e46082469b82c922fe12b413b80b112be2a7454d87710fd2007a058ca9d01622a6a104c09304120866323802d805a34da104c66322fe2acc6ec83ba836f0d5c0db411592ee015c56187c10411024e0498115157a09dc54f86c50bea41ca0dcc44f1f49024e08a804f008209dc33186011ea2024c5348aaf14aa0d541fc81b906e507e60fe8861000e271c19789210ca21fbc23787908173271c4df80b929f106e65348a55186e0d544b5868f037240ac004833483730fe41aa8f49103a30dc1b98ca707ba17f431d815503f23264436889f29290656362801f0f9206e2049c04f022a09dc78b81950d8a024a0dcc5cf05ce125c1ce4195822a013c78b86631ea2010413b813f03721d3400c8acf045a0bec0ca83f9186e342410c89df119603a42268fae832b09dc3008a4f048219f467f8cdb0a2e065217dca9d00da055a116c3cd02ae2a5a0dcc04f0082045478b86631ea2054c09f82770c023e4c0dc881d0fc2212c2fa85fb18324d5c54b83f704c608b2121c3f9184e0ec444b8e870b820dcc62480ad061506e693281b90bea20741188e3f0d9219f466d8a5714d6322c0848f2d07f2090a0dcca63152e293c54e8a9b0f863acc1cd41958a120bea08ac04f037a198c027804122fe065408a8a9f071a2af45678b37009e01043318ab506a609dc67f804f008245fc34886c504ee13ec4328a130c5a20b47448cad145a34dc336866b105e083c02582b703722e1c2a385410516185480e438d84ee17d418cd39b1585045602780410cc63d441c68319022a298c54c917f153a257c13b839387260d4c78a81cf8d461a8449b85cd03f502ce3108509016606c40e78bc6822b198c02780411ea20c6413b8cdb22fe2b3c5e4844514d22dac2fa8dd51e2a3ab4084811513e22072222c04f04ee17d468483f586a601021f3cf9328010e36331804f032a45fc02082770d820e3433e86810cfe2a644af851704ee26141cf408395321ca44af8a9b010611da1cfc72906a63d2440e85fd039212221cdc35315321ca44af8d111536020c40e8c7f1d0e411c2fe821916090e36020831984ee) (ReplayFast.packedGroup 6 0x2e451683a1157a09dc0058a91153e17bc5378977158603cc52d8d2118b61814124824d021238b426b826681e709dc0068f3100ae02e45168a9f01562af455a800b152217bc5378b371916284c4bb805f158e09748fb84cf103a033e1af835d137e1b8c10e82d88173003455e8a9f015609dc0058a910bde2cdc6458a130d8a41cc006827700162a442f7842b166a497a055c00d04ee002c54885ef109a2f7c2b380ab087a3cc408890728157213401040a7943e488c0e989c480bf002c0f6400d84ee029c2f7800d00be1e6c2b380ab16ce02e430284c516b23c842a5823b07423e449ab40b994ce294c1d2835b045902ae13b80a70bde003402f879b0ace0d941e8842b16260a5427183510c62003c11a86070ec215942ad80ab018e152c03a83e502fe045c06d88991156414a053c00b001a017c2b3801914c20e945478d751512256c13b82c5150a33fc66d867d16d614241158d8926aa27cc0138a4d143e10ac197880106a1017e02f80b9014e29ac524924714c5029e05c80a704ee017c2f7800d0dae181426280cf0fc21e9417783a126ae19f467f8efd1c4e2d6c1198366819f24a45b380cf15822a6c52b871d028208ac0e040cf96ce17bc695835b08ae296438e80388173029c02f800d04ee10ac6728ad520b2031c5b4820f04760a9c0a880b9158228a438e825104de0cbc53540b997860aea059d0a30e21029e13b805f0bde00342b3896715622a5c3668c7706b6294c3a9842b00723394114405f801a159c13b800b007f2a345448a61074a256c1628a85112e19f42b08cff19b60c745e186a10c7a04242cb855302f6271c43689bd03ce435c778829f11620c8416e83fb02bd00e636682ea806717bc49289370c0a133c5b380af165624a43628ad3103a0d8c4e389bd0ca20c140d1831d0391008e36287290066343c37287830486008c02f8fe28067133c18489bf065a0fec0d280b8801b0034019801904ee002c01c803f12d629a45578abb15161a3c52a85ef074a0d6c82c881d001218144948937019d00fe01c800d00660d9413b800b007e17bc09d82770032029c1d289290bde18145b386c501660d8449b80e90dba2242053c5ef014d00fe00c836504ee256c5448a8f007e2982053cf1d14a500fe52683a506b6029a01cc00d006600641b28277001600e45578abb007e2a2a067c8190966098201fc5ef0c0a29a482c81ff1532145c33e8ce1063a2d6c008831e807300e4006803f14ce00cc00c827714da416449b85ef010e0f5c53181170d4615840c380bb81d225b201fc0390066006413b85ef06ca00fc30380c716d2083c059cacf0bde18143038b67015e2cac88a86d901662a7449b8783019e1fa438340b38bde19f46708cff1dfa0c745b78ef30456036c8ef889f0fca0bb201fc039001a00cc00c82770bde259c5598a970e521d4c36280e916de0c0201cc033001a002c53082c500320aa41d28a8f1512256c13b8a850cfa15845a08cdb021202cc178403384ee002c01c884b009200cc52a803f151500ce01c884b009209dc0058033151a295c01fc5ef046d00ce00682770d8e0d9401f85ef00663164524403384ee1f84019811d04ed00ce2f78b2b0d8e253c52980330c0d0126215828d17562db40c982a6807f09dc363884b06ca002c4ad8a8914c20e9401f8a4d26760d6c0ea881d0e2e0b9c024876b0eee20cc44283f701e6277a024c3a50d8e069c371403f80162a244258277188228146708a848073003413b800b00722abc5458ab90bde00fc72f8a54807f09dc2f78607018e10ac5b482a702a22f0c54c40398016003413b8365007e1ca401c85ef16ce01241e88231126e0474535820d006e24a41ad81452062411c4de4049801609dc0068365007e1ca401c8b67015e17bc0248a6b1562083452b9059125210ac0638605126e2da426782a702a2190c2ab8907120221d417d9031208d01260058277001a0d9401f872900722d9c2f78c7f0eda315402482310f861b74524812712522242024c00d001609dc1b2803f007217bc63f820f166a2da201cc00b001a09dc1b2803f12b62a345448a610d8e31fc62a87c3074a083c01c8171149900e6262800b14c200e4544895b08562da41be8135051a2db407b80730ae216240248a7301760f149c781390e8e152209ac00b151a350c0fb9255143d00fe5598a6d12e62a3c56085ef0d8e41645958033912e405c40e80af0c0a0bec267890d10da268444f9442801b213400680218cd205ca006cbdf109a10f4088824504ee00342f780211cbe2ae2010c277001a17bc5ef884d087a04441228021006629aa010c277001a2f7c426843d0222091401f876b0d3a04f42f78b2b0c0e008409a89250c0a02bc7db8729099e060c0ae815b13da26fc19680b90fe6166c3f7413d84ee00345ef884d087a0444122803f0ed61a741b283a50bde2cac3038021124a181405784cf026a1ca4870813d006e0d6c62d8009208e06bc582413d8e5224943638c7f062a22f448485d1041104d60198ac0822300fc13b842b1a6a0b9423990af07e611a400a8110801b2f7c426843d00162a3454782a9151631fc107800d048a0d6c1628e3e801b10ac00681250b7634d2006c00b14c22f7c547803f0ed610ac0fb8b6906fa287c006813d026a34642df8cf686173b042f78605099e3f4c57f82e88603)) (q (ReplayFast.packedGroup 6 0x45bc0bc85fd1d3a271c4e189ef015619041ef840302f500360038edf058a2072005c083001a002c7c98041058a5002006c00d159e2f240de8007008209dc23682c516463c5c09380a1153204d440e40a1926e3b047488ef5011202ec5f780a0801b06f40208277151217bc5578967151202bc54b87290e9a0032041c663000e3b7c5918f171f2618040208277018620742fa80b10a2e020a058c277000e3b7c7c98b231e2e2b3c40e85f517922d443b58041109e02c4300800714f611dc72a40c3800e3b7c02080af04ed02e625e8a02815f2abc5588247152d02861dc8110813b001c1fb8b8506e213b40b14097a9aa283a049cce1153501f634d8a9c80af28346708a988073282c4328a96806f001c1e1887080270d6c2f7815d01fa5292007c753007100363a9825f015e0d4c40e861f0d92030c110837106ea1aac2008869061622bc480868717e5002e4a48006801317bc6b74007801a010413b800b000e002400c81c3158500260038a6f001a0104007800914b60fe40094009801e0024009c2770016001c54885ef14de004c00680410c0a02e461d400980260034020800714de003c3cd840b07a21d3413b800b152217bc1a981bd0012310c563869d12ee1b5c40f86050c0e13141b78447006e2a0426884c7136a222448f833f119e1b4412b8205055601f43288c4c806f004c3cd86f3001a09dc0058741013a09f429a85830a2241bc20d400f800e0034020827700162a4453781bd00122b1c00986d706a62b0c01b837301a2015c4bb800f125224dc61d902b059a08542298093090d00de205800f8bde18142f786070d3a25dc54f8b3719e200442034009800e004c0068277156a213414d82991a66025c0038a6f156a2134009829b14b6113414c83f704ee003402081bd158e002c5488ac30d9a327c0be80d90229001e006804104ee002c0038019001229843d08a6a8013001c00482770bde004c67283f70f4a00340208c3b041e3afa004c00700320034020800b151a0d4c1628d2a800f002c00680410012001c530800f002500c623386d1138e0442007c2770dae298c1a9846718ed001e00680411ea2002413b80370bde18142628e91023e00c45c180130dae001c3cd8f21088e083c1b8800f126e102c82c80d112523c544e589cf1dfa1aa46c084711391003e006804100623d44004801304ee00dc2f78605098a1b5c5c180071e42083c1b8840b07ee30dc3cd84470e9a41640688929023e296478a8b13014236044e6859309c6003a050c2b500221a8c350859b03f5001e2f7860520b20344494811f014224dc38e80071039028607b8ac0806f002c00680411ea2002401882771e2a00dc1b98c27150a0c7433e8b6b19c23bcc0504037801609dc006804100123d440188b831e2a2a3c2058e11039d00c600683f4801300340208f51002609dc005800914c2299c2f7884d05360a6452483f706aa20746958fdd14d6083c01b4009801a01047a88277001600244b38a8904522acc2f78353103a34ac558825f1e2a04640188753152d046613b85ef0026003402086ab01a2083c4828608806309dc006804106a63d242f78f511a56004c36b881f025622dc448803113ba32240ed8c3903f100c6457800d008209dc1fc840b02be22142a68642801300c400440978f36032469a87db05c6088a018c2770bde004c426829907ee0a6c0068f1700823d444ee881d04be0dc41b981fd041e03443668031006f328c7904031801a01047a8813f0026213414c83f704ee0a6c78b8245006e00c2004c013109a0a641fb82770536003478b80411ea2002c4ad8a4d134a32241b9844d143e083c49183dd07be3b3c0048097151a0a940aa81190061022634080890d45044645289bd021a303a07bc35312523a445b385ef1d0e225c40e89c710d2119c45288af021a3b3c7e480ab05d100c61ef815b07ba11ec23c81db05ee22cc44989bf1d0e09d2009c01300620064561800d008209dc00581c28063002c13b800d0082004c5378abd158e2b3c0de8a910bde0d4c62180e90d8a25dc61e803115e651d4760860507f2081c18489611126095c86640078d9e1b444e380070ca223c47af8ae509b5004e00681110016207c07b80191ea2010413b813f026217bc0098a69155e375455d8929126e3c54760889102573d2458540138262097c2f78acf015e04ac82c860506a61b145798ad11c62004a095c5ef025504c65678a8914c22a2c6c88a8f06a604c40ca881d072617d433f8681073d04aea008819015e054c7e986c9067e04ac1ba413588ce2aba098c221081630ea088c00d1ea209dc00580f70032044478b8acf17920b1440e89850d8a1a3c0ab41279b222072088c84d093903de006804100160b141f340f3a7362a32067c84d17be10f408840b9898a058a055c67f07fd017e1e782b2801b003454f827700162a442f78a6f01562ad459b8c8b142602e402f80cf00322b1c67881311501033e13b800d015602e402f858708ea2b0a02fc00d04ee002c54885ef153e29bc59b8c8b142610ac02f81d1158e0e84516832f019e0d441078251047209ba067c00d04ee002c54885ef153e2cdc6458a1308560744516805f069502e60068a9f01562ad40058a9114de2cdc4bb8abd017228b40798019158e09743628201175e0d7c1ae80cf137e1e0c16c40f3801a) (ReplayFast.packedGroup 6 0x50e00388628283001c456413d800e223a09dc00707d504e6003928c826f001c9c24135800e319a098c007070d04b60039564823f001ca4c411d800e48ca08dc007254d04660039260822b001c4bd4111800e2b12086c007159504260038a7081f3001c52340f7800e285206cc0071525035e0038ac881a3001c55b40cf800e2a0a066c007154103260038abe8177001c51740ab800e297202ac0072375003600380ab12d62afc51f80bb15762b3c81c82771eee366c4428873136a22e4064869d001a29a491f8aeb18422a642fa94ad036e20741b8812b059e0ebc19781a518290036003827701562afc51f80bb1576032454c85f510aa25ac81c8f771b3622140068dd5103a3d24095832308d604245138a7b0f4601542ba40c9800e02ac55f80bb157609dc7bb896b147e40e46cd88731162335c55781290187336c5f78181178502ee05580191f26375413b8e4f153102ce58c881c816300644c340ab800e02ac362804104ee112409440ab800e09dc0208019130e1b1405540af90760d341638630815750042fa8aa08093001ca2f400b83d2002a006c00d00922af4567800715962a4413b86c5158e1dfc52286e113b22b4482c40839e625002029c5ef02550126003800d009228dc5458a93151e2bb43bf8a611b2240b450f8281208a2932024c00d0082012455d81bd000e2afc13b896b0bde208441287850f0e105c4428241153101260598040801b06f40248007001a4b82024c007001a2a440298a811596291455e87191a4a2cac2f880830091014e0068a91000e2b2c5228abd015628b43a18349015e284c0258053078e052c4fc830304b60c5c1078fc516be1072057c0d7185201260038acb104a10546cd8abd127e0122055c6c50236087c38d8e9510360d5c1ac8d9b06121812051ccd714990276087827a801b00340038041013a2afc6118a690286261a04ec04104ee00644c380070bde2b1438b8fd313aa097c057860481372bd435440838f161e2430f833e809317cc184860c801b28dc00c800c806f2fa40524021827e0292006c0071526092c545816b205a287c1e49045081e29341408a608017108c0104007800e002c4c880ab00162f7c003800b10b6020c05d80b1145a026c522400b801600340038c1b013900360068a910016001c13b809d16c617bc5d58b3722ba028a006c00b001a00dc0038199009210d467282c516c62eac8ae80c3046e0682061caaf15122ac408e8a528093001c0cc88590091002e0418007001628b452280c3109e033404dcc1b013625e2061c00b0106001c05d884f0186032456181bf04da07343a540c980162a4413b85ef27362912061cb23000d02ee0058a91148a2af4059cbbb04ed02be760830881372af47ce8ac68017001c0058c1b0135027e4f78b288137010400580b1015e001c42c87a5013e3c5c01b81bd0106339400483f7170a15c42c692b70de61cf440e8d1317063a5c1b99223180a026c53e40b18016001c60d800b006e002c00380091646006430840af800e21640418b730ab22e1204fcd67000d020e00380b11322001c05780b10f4a1cfc84688590692020c5db809e8163001c05780b3016228e413b8c1b00322a14688813681670a4c00340b1815e02c400c800716463c5c2fa9340816302bc01bc00710b200da057c007001a02ac13b80cd0872027409680af170a10942c1858d16b20f82055c00d157a1b1454f82770bea09fc04ec00d000e10d40964083800e21643d289b6806f09943d682fe804310dc252400d800e213c005800d1322008406786631f2609141628c58801b0034003800b02ee213c13b80830836065c01b82c5013a02c405593708163001c041800b013a13ac006884f02ee09dc20d8197006e18cc162804d086a064c5c58b6308ae15a45b686f11e7e167433e870a815702ac961823f19c21cdc008409d80160034003884f02ee09dc041841b032e00dc31982c5009a01bc5b1876b0f3609743a3809d10322db410781e51e7e1b8c050c43b155d02763198127103a18144c284c51e7e1c2c33e80f881070034003800b16c61dac23688051dbe34dc1648b231f26020c5158a9d1b862962041c25d04ee13040a3801f002217d433e8cdb1e5a040c4e8401184f22a6a006c007001605dc5b183c1001a268c03a400d800e002c1e089748017001c427800b019a020c16280af001a25cc5158a9d1a560a5c56087bf01910036020800700162644041801d019a0b1436b884f04ee11b4057800d013a029c12f8ec11d22004433e80b3153502760208083003a002c003884f16e609b404e874a802324dc2f786051682004405040ab95123eec5584083800e002c4c880cd058a02bc0418a9d151e1b046508a1126e2001c066884f04da032431889230506043a041c00b000e264405780cd058a06f436b8041109e09dc0068083015619f448940af8546001a055c6a10b9a2d0449b846d0c323a4412f86051d820286351808912da07647e488b3116a222c47584410219020e0de8007019a01044278b731646248c1fb8f171ae100364b38a9706a63d2472e846b16e6027453c400b808209dc0058abb06a61b14041866304ee002c020835315761b14006808396a62a3a006c00b156606f40208353159e2aec362800d158225cc003827716a22c8c3b58a590d8a0d4c40e8e8704a6)))) (q (q (q (ReplayFast.packedGroup 6 0x3ddc81c89b5110a03cc42a84611076352c514835306462072079c067005619443448d010f7e01f4006802110aa118441d8d4b112a1d4c042828081bb2a6c42a84610dbd02ce4de8325029901fe2fa807f0d12056479540a39112221446181b718ee1b4419f822506e901e61a989b50e3a01e4025407d804202f4015846d00fa335c9328a19149e3c5c041c251259e0a5c169910c80fb0034015802104ee3ddc78b8cd71e92366c81c9265149e11ac44285f51496090413980a2805700ac0338a9d148628ac4b9827716d617d41a992cf103a06c458c402b837a019c5218cd714b200ac1408067148625cc0b98696805700ac033800d004209dc54e85f504e6167a015c0671486335c52c89730042045c0f583c704ee215423080a50946124c547402180560084037c0f701a209dc67080cc8097222444288c300f900ae010806708da14dc015804b147a259c5598229144a486c505835319ae086c9678d9b072203fc07e89af168a360436788691eee2212025c04108da0084015827700de14dc7bb8821104a1e1c20b8405027e22240308873136a239447d88b10246030c025406f80ce28ac5088d8b153900ae0108537001a1b5c033826304ee00ac0378967156608a45058f7706a63d246cd9039111222144da88c300f201f611281f310d101e612b8d81072203fc328406f805609dc13180210a6e003436b806f027e335c6cd9039104230bc49b8785111201844398885136a230c48388b10e3a048c1a98d811e92277c112855720a60dd2037c2770042019c5088ce1153900c674e83a302b900860108031022a03e405d801d06a609449678391035a09dc06685f516d602ca018c02100ce11b40978277005600c44b38ab30452289490d8f7704360d4c9678cd71b363d2444480610722239447d81ad135e116c14b870f010212647a5850d00d3146c3f8403188da008408b802b006209dc0978821104a3ddc3c38417080a04fc4448061136a239447d812300fa012e49b823914420d4c12892cf0112023422d849900d100c613b812f001a1b5c0338973145600c4392821b07a220846cd86c103321a842bd8af68063335c52c4021822e019c0de800d0dae09dc0158021022a034406b83531e92012c03782810bde3b0440e8937011200c2037c277019a120c67380ce804300ac13b81bd001a019c037802112ce2acc7bb83531b363d2481c8885008a0a0454b848308d629e2022cec100a5008603783d1005609dc0de800d0dae098c08b806708da008409f8d9b104249744128c2f126e1e140308873110a23c448388b110f6011403c8281090624cc4ae8a7500fb19f44e88cda80f317bc82c83690c0a414c2588556804309dc03781bd001a045c0338021050201f403c8a7f19ce2a72037c02b009709dc02580d1015603341aa867d0bea207468086c5019e0324233848301b1012e033806f030e05c43a0804b0906028c66b81f1149d01be66b828680cf06f4033801907c62b0a033c0410032059c020801904ee1f84033800902fa03ca033c0dd010603b4033804122a601cc037836b027e308c5318a5f0c46286a06ec0670082006413b80830fc2059c06e81171846021a0b3c277019a118c08840dd84ee1b5c0d188211b361df43bd813f004205dc4398353113e03742fe8d2a81bb0d4c74389bf01ba225c17c897c813b1ed46bf807480cf01040338277153e17d400c831880cf01040b780670082006413b809d02ce066c004939b151a30a4507419b84ee00249cd819a833b07ac42985e50c5e5014403909b0d26049426f931283370064546896f153606041a994050cf6049417a864882cf02740338041003209dc041873f02ce06740d2819a833b0d243ef83c7072a137a04ec0670082006413b808301da02740c0819d08c605e45f18a75140e28841d183531d3a0944695851300863a1c68285fd1e020844582419d80ce020c31587a9100e198445388c903d6214c26f84a5033a01d45fe838b0d5a0c3a0c0c96f153629f43118a28813b019c04180ed0082006413b809d030206940b3c73f08c2059c27c827a834b3c5c69585f526c9060654d8a7d08ca283a04ec3490e7e214c3d4809c80cf010400c827700ce00240c087e101061b5c13b80190082068c0338009273505f6614802080cf019c020816f86a609dc06685f5003205f2033c7e101061b5c13b80190082068c236816f00ce32ec42983e880cf061c1e886cd02f2066454b806714f10666366802f24ba04fc6cd816b136a288447083531d3a022422d8b2882df09dc00c804103321f8404186d704ee006402081a30d9a04fc0b78d9b06a634ac2fa8a9714421c948ed8251168a1c342d2815c82df134c230873d104220943b583f704f60f6c0b741a3956225bc54d867d0bea208469e925d0c7a15dc57b419b94ae2a34600899c8333335c932819794a6295c527818f8cfa0eca0c3ccd703071ef452940a3814628da0c0d39b022105f6695811082f730ac50941798e4a1c8c50e4177967620820b9c5ef18520292051c0a301b105c666b8a5282d702dc410416392ce29e454b86231449057e0fa802f1369057641080891795020e0068019148a09dc54f85f50105056e0d5863c800f1dfc003849482af001c0cd4155800e10ba0a9c0070859041600381048297001c0c74129800e04a20a2c0072531) (ReplayFast.packedGroup 6 0x33c09d8d23032900ce06481090e3a0344055827702b200cc06c41598006231c08d412581be09dc085814a81bf049406f815902c105be8a686f30b02020a0b0c1c704ed056601580df02b2049413b80631042456c65888251eee2fa49ab838f178605ac1da8ee90d9e3192031c00301de018a06fc159024a045c015827708da042c3a5816110421dac0b48f770f0e059c06f8a890bde085a06fcf75126e027c06f85cf16821aa43408af4813f255c50e835b136a027a0b4c973014a2a3a0b3c94f14b229347bb804082c3000c015810b024a1d2c1e181590006429441088250ed60fdc1ed866e82b300ac13b8e2b02160282092c003005609dc0928e2b04762364410876b0df613140ac8f5925a50496092815f800620940aec3f71a9104960158125014209da097c16915650286050815d0d8a057c0978a9682bf339c094415d998629fa092c003005601940138e2a805700ac00c81110d9a02ac1ad82771c9e0332087c0c906b6342c06640f999ce0332033cfbb01b100ae033802b01f2000c58680b081f31c9407c4067805600643f0827700ce043c5f1812514ae1b34098410f803200ac033815d01621f8413b80ed17d2043c092cb9514d61b34092415d84ee2f8c0cb8b9514d6299c0c78a6282b33d645264067805602c400c806702aa06040abc2770d9a4d5c097909c82ab000c39f898881fb0d6c9674067800600ac0588019004e019c07682770012043c72f8ea880cf000c05880270056006413b915b26ae209441085f50cfa336c6948d2b0c7a0e243a78b9a8057000c058801904ee01ec015806702f2042c0ab80ed0bca00240aa80090e261c9450f80fd1441055e0158725000602c403d801904ee28944a38a29031e2882085c05d000503f60818c85098a313c189402b800602c403d846d00321f8413b810b00560604366813117c603f41d18157008a3a741c08a2108b20944021827082af27ec6e18a068057000c015810b016201ec00c827701da002408781551cbe054a0aac35b2585054e514953b1535043e5f48009021e293a015c003021602c403d801904ee04fc0158093952e17d42ce402b97c609dc7ba81530126063c1c08a2104a200aa0a9ca0f031e281a09fc1a114a5042e00180b100f6006409f8c73033a0604366810a827f000c058807b003209dc02e81810d9a04c41ad881d0bea257c54b8a751eea00c2098ca4f149604be2fa82d4824b298c0228a00823326c4001410f94ae003c526410b84ee0674004881d08ae0d6c16a8a4a81ff29548958a8a81fb29d40228a0280931c5c02440f994362e5450c40f397c2000a06ec5f5003900ae0af93d700562e6a05ec4cb000502ce3a586f2810749d44c684f281030df400140798aa2000a033c0030e4a1c7450c807b14b1015616a80ce808b0d6c081881d0bf217dc59690411f92116412b89a713821c1c69f87cb05690106006882502c24162015c5a513dd00361b28003801a0104086800307a500360018f51008209dc015800d008a045406c85ef06a63c540668b6b18a20904448400d80063d44006804104ee019c022811501ae0d4c06681670bea01a4072801d019e0d3c05d40458082308c015c003008209dc033810914da254c1a98f771b3640e4442802b008a2982015c041000604240338a6d1ea240e41a98d9b04ee3d247bb8953001a1b5c53185f500d2007452f8a1b00f2120c5004003800609dc5228a9f0bea0d4c150800301060154230808110aa2914033807f016602f40f5802b01e60d3406e84a50e96108c8c1900725e503ce3ee8d4a81bb18bc42a8277024a0d3419e90d5001616240a940bd952205ec54f402b8006118442a8067158e07ac1e389bb0056108c54090070e3e0b42059c05508c2020c03f9152815b21541a1810f28aa18c479c408381021b5c001827700ce2b1c5228ab501062a7c6788b37153e2a442f7810d12ee321477a88210f0a1e1c03088f10881020e001810d00ce4804040800304ee2ad402a8a9f0106028e6708a128107000c0338ab5158e09dc54f8cf11502020c31684ef1b9a055480380730b0624d437d4083821a32ec1a7408180062af40338003158e330c086407f88422f9202ac00300a901f619587588097257447488f1111a09a403040219a0e415a00ec251052e20743e3810b0721000e033800301ae03e400e80f7076e1c74236802107a2033413b85f502020d4c08c881d135e040c3d18d588043000c07c801d01ee02ac1aa8277019a17d440e81310206353a00ec0670006035c07c811508da008400e80bb00960f441a980830199012e033800301ae03e401080bb022a02ac1aa92cf08b2315c066402180ce000c06b80f9022a0084025827706a600ac06680cf00d33d24235404b837a0032015c3c704e6055a001c1bd004202f403e83d1001a1b5c015802108da1c7481c82771eee366c5c789b3110a03cc47e80690bea52b40db812b1a56207403f832300062e3c44281b710e6227c44488c3136a238411280a300960dd405680fc80d340e438e8f771b362e3c4da88e1110a11b434e83d106a636047a489df1a56037454d8631033e03fc12887d30e1e116c04084991e9601a405940ff910a21a41a98873113e222446189b511c222941128079171a1aac7a680fd890a3f2422d40f384ee008403e802b0f7e1f0406e85f51b36)) (q (ReplayFast.packedGroup 6 0x1ec027949f010a0eac1ad8943140e280c50783d508d502ae00080a7159e02cc02b949f25061b143bf800100ae0e5c05540b38006029c13b8065023202840a540ab800643e441140a784ee02c404fc10f0155025e1d48a1c811f0ea450f408d875228aa027c04f000101b61d480ba80d30e94084405b941a0ef45344057875603da029c3ab1409013e1d589fe808b0ea45124043a5ca000a01ac043000500c600183c30c56219a015c08f0005008e5258a4d179e295200fcb7d0981004e097877f00ad00060008013019a007c05540218a1227044c083f0803f03dc13b85f50206027a009c02b0002035c055811504ee03340098069019d004e0018001019a00ac01080ab0026042406b871d022a1a7413b8517003e03645b580230192009c01a80ba804700345b585f50d8a2f9c4928c7706c6008c02d83fd0c0a06e4133401f804200ac00080ab0026000c4d8811a8027035c08a82770216033c03480cc8003000c015801f0062000416280450c0a2084262876b0df6013c379400180560004018801f04ee004c9c482c517d201143038605104a3ddc9c5811f1042035406584c50ed60b6c439888516b222c4029854b27860f640c84045803e00049a440138006145c01580010062007c13b8117004e0b145f481690b96004c5ca8a1b06b60072009c02b0002004c4a78a4914321c7443e8f77192e09446098033936a43fa009ca5900da03f45154001800600c400f802b04ee11b4019800117c6004c04682c5012e416441286051042031c1fb84c50ed64774059401384ee2a3c2f7859e8003000c01980310dae007c01582770a2e011400982c517d201447b880a70c0e3ddc4128f751042181406383f7110a1dac00083832516152c02983d92785029e5428d89013f0d6c247405188da0142009c0450056007c018803304ee4b047bb8f71013e17bc3058f75185e2214507835b002604aa04fc003151a029c0ae8d9e808b000c015801f006200cc13b8a5912e62a3c50885ef153a01143898725289228aa022c103050a0112019c003004221542368031003e00ac13b83c303d6042c019808d17d20b1404b8607104a031c1fb91dd0fa9025e539809380d22a12046c02b003e09dc028c1670f0e2082019c0030056008408581eb078600c400f8277151e29fc82c8a9d018e4ac41bd80fb029100c60158e2b006200ac567801f04ee00cc9968bc9058a012c6618605028229ec263846a80970d6c093403395762a3c5e78a7e8063007c13b810b00620b146618a0d01fe2a642ba81030f4500c6015801f04ee2aec52c8203151d007e0158277003e00cc01882e117c6012c0288b9514c601a61ad806880a3280c5bd8a5e809729244ff8a4b02da293a018c0030056007c0198031004209dc46c874b00a2427402585cb0bea055c6768ea901f60afc29c404b803e00cc84e894f1432188c2e54033806200ac00f802109de000c8a98339271500c60158e2b003f00c4010802b003e00cc001804b04ee0d6c04680790e96199429c408da53e17d4695848a80670084025827713fe04c4527929b102e264a00fc003004200c4037802b04e60174019801f012e30bc0a9406f800613bc021c33922a500ce52c8a1114560d6c9ee8a9c80630084018804b0056010c13b803319862a642328a7a8097000c31580ef078607ac0a789b100a1010e13b8abb14b20d6c6858a9c806300ac0108acf00624cb413b8bc900061984661808f1532289c1ad80dc8067330c5064031800601740158acf17922aec52c8a110d8a011454e4021804200cc037402184ee010c01080330062012a044cb9d0005012e08f838f193209ac530877518c5010e010934a80630084019802b04ee02dc9c4838f045d0086019802b04ee02345f1802100622acc5298a0b14f22a247b885ef06f2181410c86d109ed00c6015808d04ee0084410803317c602d436b846d104a0b6c0b38f75027624dc7bb89b50062010c04f4031800620940ae80b4804300cc046802b17c609dc0108ab314a629e41ad8069152d0086001860100660234015893317c602d436b8277104220943b583f705b600c449b878501261d2c010853902fe060c05c89b5008733c4092402190421e146178a57145229f47378de91eea0d6c02180210112012c29140938006477411d83c10b1e0db2018c02b016a023413b89331042209416d803317c61b5c52c8a7f14223dd41ad803115822bdc03c857b0afa0ca4515408d816a00cc0158277012620845f1808d1566294c5058a891ee2275c3c2876f0bde0de482c88fd110a0cc41ad812a811b000c28b86d708da09dc41283f705b635240b38f75027630bc4eb89370f0a23cc47e89b5110a23b438e8123011a52b42fa867d108d023649b8123011a3da42f7860502ea4fc426d413b951e17bc302835b1a5630b2049c0b5006609dc05b8a5314160d6c0498a9700f24f7451240b7816a000c13b803300562084412876b05b62d9409f8be31eea03e43c28937136a04942fa867d19fe2f0c05b863d096a1b444f6412593de0e0207cc6c103522a7205ac02b016a037e5ba8ab2816b09dc1438acf17923dd4410882505b604a42fa8cdb0cfa2f0c05a86a107b215ec0958884806709dc06f80d1024a00cc09d80f9019d04ee0018027023500ce06f8125021200ac06b871d01a2045413b80c90066) (ReplayFast.packedGroup 6 0x8201fc02f000a035c35c8d0f0af200fa016c005006e02ec011802f00d2032406b8109022a1e043c1803f08a611543628251168a2ec406687c70a1200b44f4403f80460014084802f01ae0cbc08a800107a239d482880da806f09dc00280cd0bea00bc06480d7022a1b1407482d5103a033c1ae835f023603643a9801f938210fa00ec0ab22a601cc03d80ea800b00240028820801300bc02a8ace800b00145f48277001200743b787850f0e20940298023005e007c9d7800504ee20945f4801d009e045c5428623007d0076017811702d1001600f801d000a00bc031874b006e1dbc0c0810f22a500de0178a2b12e62a743118a7e803f00743b5802f00020174098806d004e047c07886fb018e1314273927501c642ac935926f0c11007613b8037004600bc08b93af003e017c3bf8787247229a454c8a270bea188c64b8251003a011c137835d10f2226c04f405f803e04743a68abb14da28ac54e83ad0f161e2401e89e90d8a0944495870d0b4a14243e7893b05fa0c1c8288884806f0014011802f0232262c13b8be9006e1dfc53480d3153100de08b803680ab24cc01380518e3a1bb201fc2db14c2256c5478a1f08261e14019c033192d0016011802f022e001413b8009007e20840b48be9104a1e143b78787009e014c0288a8880a7045c303818b00c22214483889d0662024a028c02314c22a143f48296809f286c50f80d3144100fe01f804e800b001413b804f00c6058c01780630e9602ac41088250ed60fdc1ed8127018a008c0178821104a0b6c54e8a6312be01ac7bb87e8809f00bc13b8acf003e037c017800107a204a44108bc30186209433e85f5030a22c416d863d0aee21ca002c0ab005e008c000813101de049406a80a1000900fe5e98140805f008c0008019009e00bc088803f10a2014409c80cd00a61b3402a403f84ee00bc06685f501a219f402781550176006408881150e4a1b341288c25052e033c3e587cd00c61c342b0889100ce142449d402f8002013c0aa8019004600bc428805302f200fa029c14f0b561ed406a80a7024e064c7f3403f800200bc02882c50032013c0aa82770fc2045c5f480a5143e2a149118a8d04a2476c69588970e1a0d7c4e083990d12337a017c019004609dc3f08117005e2fa4052803e805f013c031815502c609dc00080190046013c0aa806303021b340bc8821005e20943be83f702860a9c0a88bc31442298c4af81ef00a5000e02f800282a70a24001414f88a2000a0a5c2d7000505261b68002828b0f94001414398be000a0a0c1d1000504fe2508002804f009c001413b82ca000a09acbf1000504ce5a3800282632364001412f9666000a095d0610005049e6818002824b15b400141238cf2000a08fd4d30005039e0738002823710c4001410f8562000a085cb8b000503fe29c80028117022c00140e381c6000a07ec337000503ee6c3800281e3431400140efa4be000a075d28700050396657800281bb4694001400d801a279a06dc00d13c503568018002819742a400140b9a14a000a05bcfd9000502d66a88002816710cc00140ad81e2000a055c0ef0005029e0758002813f0034113409b8706000a04bc37f0005024e00680da811f109c001408d8852000a041c41f000501ee11e800280f308d4001406d8476000a032c3c1000501761e2800280af0f0c0014053a3b62d143e58418809f000400c8277009e014416280b101b204540648111019a1c5c007405180062144077915308e6361c89b851110862e7a027c01904ee02c408a80c9022204d406880cd0bea207444b835f19fe1584022c7171771008e0018001083e0f0c01194d3166607441bf807101c609dc4bf8b8b08c2005c83081df0922127a011c0010046011400183c3083e09dc5c5846120c250342488385093e03ac0ef82ca803f007c4b94045800600049ca80650502011406480cf179e09da022c00300024e54140802308da045c13b800107a220840b48cc30f0a1e1c4b580408047000c4bf80018002008c02280e08097240c00140458002008c9d78023000201a4001804511b208ec025800304ee00041cb882507ee1ce41c2404b8046494400040458002008c03480a705824aa43bf80010046208403440238002008c6fc8023000201b4027802304ee00041cb804b011e17bc022885503d601443028825098a0fdc254830d0df5014600080230096023c08b8050808b000c00080230096023c02e809704ee17bc0da811708da0114028808d0c0a2d042e78821104a04cc01286810f0e102404d405184ee17bc3f08605004a0292027c023000201b40118001009e0234661955e809f0004011801902862082025c003000203bc1cb82b88047000c13b8001009e008c02b80530bde012c11d80930c09012e00080232506015c66180b1293d008e001804f04ee019403c80230096014406b80cf00f6000c11d8065028a32e408880e50df602b42c6808280f7000c06c85ef01ae08ec0689059018e4a0475f876b0f3a04f46264051800601e4032804f004608ec08b827702d2014403d8093898a35da03dc00900f618145f4809280f729cc6428a748097000c3899448804709dc04f800300ca013c13b8001072e008c004804b0a42416203cc00300ca013c13b801900f6261c06480d9179e033a027c00304ee000405588d900f2))) (q (q (ReplayFast.packedGroup 6 0x2d40068084802709dc00985ef0016000405a80050049004613b85ef001601b40088027966a026a009c0010032002c00f800500da002438980130022026c07a83ef0a221f5c2ed88210ed6346c4078345125d009630380c7002b2f4c0a240139b720022008c0090e260004047808d0139003e05680bc801b002c0048713000a000407f808d015a0512005c00b00121c5c064400b80122b3c00c824b00920026006800f01ae001407b8009001604241de827701b217bc08a80cd11062dac08180290f46123c284901706ba269c4e386510e11003e0068019019a003400480d9022209dc2f78115001d002600680cd001a0044009813d000a03dc08a8277001217d4081829719da02ec04280ce8027003406680090002002c008801f00760354278800d0176001402680f704ee17d408195390c4a033c27d873d29ad0046002800d01ee002c08483bd022a09dc004801901ae03340b68ce1019e01bc068400b801a00040048461016a002c09580bb092200bc088813d0131003600680050002004c070801104ee00245f18bd3028a031c07a905907de28145308a8d0a223a7443e80250b26009a009c011001a000413b8009000a00640708bd3028a031c07a83ef089614442c98be920b228145308a8f051e21f40128f7721b609644cb40118022000401b800d000a09dc0048039028a00ec056806d002611a4015801518de454a015c0ad0096022c00b8fe6802700dc006803d000200240028011007200ec042801304ee0384934887d17c601b40a280ad07da0fbc14e820b02a200ac2fa870b0202167c14886871dc626d44de82f5007e4e7403a84f102a61dac59f403f9622012a015ca9d153604142464013800a283c5088a0717ba280a008c037001a001401e80e104ee021c07c8be310fa3b8c7bb801310e622c4008802b0cfa30bc558403d8002002400f8bd3007700040048005079e008413b814501ca02b403c803b054e12dc060403b84ee0fb41f782c30182024400b4037801a00240028001006e00e40a280ad11f203fc803807500f60adc01082f30516039201cc8f901a900de006801904ee001407080f9010e2f8c7718f7710fa21cc4da88b10022004c2fa8101005619f4343810315ae33b4328814c805709dc0028c990071004e13b800501c23ddc043887d1dc62f8c43988b1002226cc0048a97004a075c49b8bd48023001400083d1140e030c505400d80120044015827708da002c0098f77000200141e8882117c61e1c412800d008206240c58a051b120482008c009000202d4230812b00161244085808304ee004442a82c7094a063400a8017011603ec8a940118012000405a84610256002c248802f0216054413b80111786051a017c4610216020c27c814b0c6220d40d985c480170004230812b0216020c00480050032214c01780f5024e026c07d8d39020e212404a8341252e06ec35a800b0f6a4c12017c85300320004230812b021609dc0048005005a06340d98d630f6a005400b813503c60b0c04580fa805b020c2529297068e041c04d80ad1be500ae0008005016a37e2009c013151d009e4468176804b00140e58455017e11ec1fb80c702890086039807b0195007e036873f01e61bdc3da80ad01d5004e0028be300020f442f78825014a20847ac83790afa0032004c0090192004c13b86c501ae001407b8115019a17d4080881d01d20d741af801e8027002400c8111000a03dc13b801302120ef406680090192001407b81150bea040c247835d087e0d7c0808044802709dc00480190222001407b81150002020c2308853027e033405d85f502064d0414b862506ba0d7c3e68101138100264c380b104ee1d3400488210042262a004c00100120014009802510460fdc072820f281a0fb45ab844b141a289c5348a9904a20b7a012c009000a004c0f08bc9016209dc0128a0d144e29a455d8a9924723b8c7bb810116d63f84a81888504aa093c460809f038900960048013000a0784058877f00bd004e00480050162000413b8083021611840118d7900fe04ec1a680ad0116005c16380f900262082004c98704ee1d3400480218bde00041e88021104a18142098411004a4164410857d00c221cc48388b120a612bc03e40098012006401d402180422082011c45d057a04aa010c5ef00020f44412860505b600942be804080132084125800500421e143c3877f141a25ac54c82770bea04045b5800900b629a42ba81030f461424247835d06be0f2c4e083271fc1002654c82770bea0004002808300ca04cc015810b08c2002409581490aea01dc261402184961d340028277003228444b98abb0f161e243628a9d0bea05ac40e8ab316d604040108a6d077a00f4495811302060d741af82af087d008600080fd22a5002607e813a800b002400280cd04ee00fc010802300d200bc06b8109022a045c59f8027017604b43118c970f8e00dc0674027804204c4017800504ee03642f7803f0042035c02e806d004e00b407880cf016e031c0888137055a182201fc005019a1dac01680bb04ee00840118069005e035c0848115022e188c14b80cf0f921f1c64b803780c6011c06c88770ea62232016c021000201740368d83023d00860028023005e01a401b80bb005a035c0848d19025a166c06680c9022a09445ab803f13d22ec4109845506be) (ReplayFast.packedGroup 4 0x2245098a8104ee119454f40178bde056c9e14015936a053405485950c790046000800d000613bc01a80588017000c00680012402003400082770022001c54f85f500162a043a58cef021e284c02b80b90026215401881eb0246010c3ce816e80270004188400b8002003454f8a2d0026215400a8a130016020c230802300fe02ba005c103074e0944005401590aa015c0f58123002a02cc06e84ed0b06401c5ac4015801a0c340404013800209dc0098a9f156a028c006827700ae0054041810b08c2008c097811f0042025c060834d00e2127c0ef8016802b00040018ab514b6161c4108001000a003c0018e9b15221e1c3c28b530da227b45e1401380022a7c2fa806f00c62cdc2984011800e057c0014007801e000c00080071579003e0068001158d0036001800100320772005c0012082296a004c82100050016000897680070434000c0090002002c001871d0e4a1c8c06b80bb019e007c00880d8800700040048005001a014400c8013001e2f4c001400f801a0024009800500a2002c389800f0029004e0048051003205e4000800b0e260014041810b08c2214c095801301ea026c09380fb020e34e41a085271aae06ea009c005000203b46b1802c801b09dc005800900da004c0068d750bde20941fb8026801b0024499800b0002)) (q (ReplayFast.packedGroup 3 0x3c516823900160e84009869d0f0a1e1c00482c504ee005c345800f0002002c537832f0002000c002800f001629bc22987f110fa005200bc76b0f7e1d842a580190002000c002800f04ee002c1d08009152229bc00d80170ca1006600080050006003c3e387850f0e002c5378af903cd004e0008005001e000c3c28787153e09dc0058a6f156a2cdc6708e8100650046001800719760222004c00d0002001c0048011145a021491e401180020ccc007400980120004006800700161dac00c93430026004400e80390e960f3c07f83db01cd004e0008007156a09dc54f8ce10026284c0318a80803300043b580070262) (q (ReplayFast.packedGroup 1 0x29bc3b58009145a0e843a5832f04a2200437a40098002001c3b58009152201b437d84c51eb209da002c00d0002000c90080030a2e004441080010006) (ReplayFast.packedGroup 0 0x3104200340078001000a2a0438f80070016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466175 : (runProg 6 (evenMask 217) (s2466175,get4 s2466175 0) p2466175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h51 h58 h61 h63 h64 h110 h123 h127 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2466175 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2898,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z806 1),Z4019,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,Z2117⟩,⟨⟨(R u7 Z297 7),Z3372,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z989,(R Z4110 u124 124),Z989,Z989⟩,(R (R Z1613 u64 64) u160 160),Z2386⟩,⟨⟨Z481,Z3665,Z481,Z481⟩,(R u7 Z1124 7),Z1751,(R u51 Z2607 51)⟩,⟨⟨(R u6 Z635 6),Z3940,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1938 70),Z2765⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,(R Z4038 u107 107),Z863,Z863⟩,Z1509,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3420,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1013,(R Z4130 u107 107),Z1013,Z1013⟩,Z1635,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3817,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1165,(R (R Z1823 u44 44) u164 164),(R u51 Z2654 51)⟩,⟨⟨(R u7 Z688 7),(R Z3960 u107 107),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1380 27),(R u7 Z1974 7),Z2787⟩⟩,⟨⟨⟨Z141,(R u127 (R u123 Z3254 123) 127),Z141,Z141⟩,⟨Z894,Z4058,Z894,Z894⟩,Z1529,(R (R (R Z2300 u46 46) u61 61) u173 173)⟩,⟨⟨(R u65 Z399 65),Z3491,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4158,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),Z2480⟩,⟨⟨Z572,Z3902,Z572,Z572⟩,Z1198,Z1847,Z2689⟩,⟨⟨(R u71 Z730 71),Z3980,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1412,Z2013,(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3317,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z4091,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u127 Z1564 127),(R u110 Z2366 110)⟩,⟨⟨Z448,Z3608,Z448,Z448⟩,(R u70 Z1089 70),Z1721,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z602 u5 5),(R Z3920 u107 107),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1234 57),Z1886,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z772,Z3998,Z772,Z772⟩,(R (R Z1452 u61 61) u157 157),Z2049,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2904,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z4023,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),Z3378,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z994,Z4115,Z994,Z994⟩,Z1618,Z2395⟩,⟨⟨(R u27 Z490 27),Z3689,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u71 Z1139 71),(R u51 Z1760 51),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z3946,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1336 27),(R u110 (R u70 Z1946 70) 110),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z871,Z4043,Z871,Z871⟩,Z1513,Z2260⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3427,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z4136,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1639,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z554,Z3823,Z554,Z554⟩,Z1174,Z1829,Z2658⟩,⟨⟨(R u7 Z697 7),Z3964,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1384 27),(R u71 Z1988 71),Z2792⟩⟩,⟨⟨⟨Z164,(R u127 (R Z3261 u125 125) 127),Z164,Z164⟩,⟨(R u27 Z900 27),Z4077,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1533,(R u110 Z2306 110)⟩,⟨⟨Z424,Z3519,Z424,Z424⟩,⟨Z1057,Z4163,Z1057,Z1057⟩,Z1696,(R u57 Z2496 57)⟩,⟨⟨Z576,Z3906,Z576,Z576⟩,Z1207,Z1851,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z742,Z3984,Z742,Z742⟩,(R (R Z1423 u91 91) u124 124),Z2022,(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3321,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z957,Z4095,Z957,Z957⟩,(R u127 Z1576 127),(R u110 Z2371 110)⟩,⟨⟨Z457,Z3632,Z457,Z457⟩,(R u70 Z1097 70),Z1727,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z612,Z3924,Z612,Z612⟩,Z1275,Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z781,Z4002,Z781,Z781⟩,Z1462,Z2061,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2909,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,Z4028,Z847,Z847⟩,Z1496,(R u110 Z2156 110)⟩,⟨⟨(R u71 Z311 71),Z3385,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,(R Z4120 u124 124),Z998,Z998⟩,Z1622,(R u127 Z2411 127)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3696,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u71 Z1148 71),(R (R Z1796 u107 107) u115 115),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3952,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u110 (R u70 Z1951 70) 110),Z2778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u110 Z3204 110),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z4049,Z876,Z876⟩,Z1518,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u1 Z376 1),Z3446,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,Z4142,Z1034,Z1034⟩,(R u1 Z1649 1),(R u110 Z2465 110)⟩,⟨⟨Z563,Z3866,Z563,Z563⟩,Z1184,Z1834,Z2662⟩,⟨⟨(R u7 Z706 7),Z3970,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1388,(R u71 Z1997 71),Z2797⟩⟩,⟨⟨⟨Z190,(R u127 Z3298 127),Z190,Z190⟩,⟨(R u51 (R u27 Z907 27) 51),Z4081,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1537,(R u110 Z2357 110)⟩,⟨⟨Z431,Z3545,Z431,Z431⟩,(R u6 Z1069 6),Z1704,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z580,Z3912,Z580,Z580⟩,Z1214,Z1866,Z2704⟩,⟨⟨Z751,Z3990,Z751,Z751⟩,Z1428,Z2033,(R u127 Z2834 127)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3326,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u148 148),Z4100,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1590,(R u110 Z2377 110)⟩,⟨⟨Z466,Z3641,Z466,Z466⟩,(R u70 Z1103 70),Z1736,Z2586⟩,⟨⟨Z619,Z3930,Z619,Z619⟩,(R (R Z1291 u58 58) u154 154),Z1905,Z2756⟩,⟨⟨Z789,Z4008,Z789,Z789⟩,(R Z1478 u125 125),(R u57 Z2072 57),(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2927 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z4034,Z854,Z854⟩,Z1502,Z2181⟩,⟨⟨Z315,Z3412,Z315,Z315⟩,⟨Z1002,(R Z4125 u107 107),Z1002,Z1002⟩,Z1628,(R u127 Z2424 127)⟩,⟨⟨Z528,Z3756,Z528,Z528⟩,(R u71 Z1155 71),Z1800,(R u51 Z2650 51)⟩,⟨⟨(R u70 Z676 70),Z3956,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1376 27),(R u7 Z1967 7),Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u127 (R u123 Z3244 123) 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,(R Z4053 u107 107),Z884,Z884⟩,Z1523,Z2276⟩,⟨⟨(R u1 Z383 1),Z3472,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z4148,Z1041,Z1041⟩,(R u1 Z1656 1),(R u110 Z2473 110)⟩,⟨⟨Z567,Z3898,Z567,Z567⟩,Z1191,Z1841,Z2666⟩,⟨⟨(R u71 Z721 71),(R Z3974 u124 124),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1392,(R u71 Z2003 71),Z2803⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3305,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4086,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u27 Z1546 27),(R u110 Z2361 110)⟩,⟨⟨Z440,Z3550,Z440,Z440⟩,(R u6 Z1076 6),Z1715,Z2547⟩,⟨⟨Z593,Z3916,Z593,Z593⟩,(R u57 Z1226 57),(R Z1876 u5 5),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z760,Z3994,Z760,Z760⟩,Z1434,Z2042,(R u127 Z2841 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3352,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z985,Z4105,Z985,Z985⟩,(R (R Z1609 u64 64) u160 160),(R u110 Z2381 110)⟩,⟨⟨Z473,Z3649,Z473,Z473⟩,(R u7 Z1116 7),Z1745,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),(R Z3934 u124 124),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1306,(R u6 Z1918 6),Z2760⟩,⟨⟨(R u1 Z798 1),Z4012,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1482,(R u57 Z2080 57),Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2901,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),Z4020,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,Z2126⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3373,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z990,Z4111,Z990,Z990⟩,Z1614,Z2387⟩,⟨⟨(R u27 Z484 27),Z3666,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u7 Z1127 7),(R u51 Z1752 51),(R u51 Z2610 51)⟩,⟨⟨(R u6 Z638 6),Z3941,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1320 u89 89) u122 122),(R u110 (R u70 Z1940 70) 110),Z2766⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z866,Z4039,Z866,Z866⟩,Z1510,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3422,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1019,Z4132,Z1019,Z1019⟩,Z1636,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3818,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1168,(R (R Z1824 u44 44) u164 164),(R u51 Z2655 51)⟩,⟨⟨(R u7 Z691 7),Z3961,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1381 27),(R u7 Z1976 7),Z2788⟩⟩,⟨⟨⟨Z161,(R u127 (R u123 Z3255 123) 127),Z161,Z161⟩,⟨Z895,Z4059,Z895,Z895⟩,Z1530,(R (R (R Z2301 u46 46) u61 61) u173 173)⟩,⟨⟨(R u65 Z405 65),Z3495,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),(R Z4159 u124 124),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2486⟩,⟨⟨Z573,Z3903,Z573,Z573⟩,Z1200,Z1848,Z2692⟩,⟨⟨(R u71 Z732 71),Z3981,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1413,Z2014,Z2809⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3318,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,(R Z4092 u107 107),Z951,Z951⟩,(R u127 Z1569 127),(R u110 Z2367 110)⟩,⟨⟨Z450,Z3610,Z450,Z450⟩,(R u70 Z1091 70),Z1722,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z604 u5 5),Z3921,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u57 Z1235 57),Z1889,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z775,Z3999,Z775,Z775⟩,(R (R Z1453 u61 61) u157 157),Z2051,Z2860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2906,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z4024,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1492,(R (R (R Z2142 u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z3380,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z995,Z4116,Z995,Z995⟩,Z1619,(R Z2406 u63 63)⟩,⟨⟨(R u27 Z493 27),Z3690,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u71 Z1142 71),(R u51 Z1763 51),(R (R u51 Z2617 51) u179 179)⟩,⟨⟨(R u6 Z650 6),Z3947,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1339 27),(R u70 Z1947 70),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z4044,Z872,Z872⟩,Z1514,Z2262⟩,⟨⟨Z368,Z3441,Z368,Z368⟩,⟨(R Z1028 u5 5),(R Z4137 u124 124),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1640,(R u110 Z2462 110)⟩,⟨⟨Z557,Z3824,Z557,Z557⟩,Z1176,Z1830,Z2659⟩,⟨⟨(R u7 Z701 7),Z3965,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1385 27),(R u71 Z1991 71),Z2793⟩⟩,⟨⟨⟨Z187,(R u127 Z3292 127),Z187,Z187⟩,⟨(R u51 Z902 51),Z4078,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1534,(R u110 Z2311 110)⟩,⟨⟨Z425,Z3521,Z425,Z425⟩,⟨(R u6 Z1060 6),(R Z4165 u124 124),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1698,(R u57 Z2497 57)⟩,⟨⟨Z577,Z3907,Z577,Z577⟩,Z1210,Z1852,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z745,Z3987,Z745,Z745⟩,(R (R Z1424 u91 91) u124 124),Z2023,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3322,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z958,Z4097,Z958,Z958⟩,(R Z1581 u91 91),(R u110 Z2372 110)⟩,⟨⟨Z459,Z3633,Z459,Z459⟩,(R u70 Z1099 70),Z1730,Z2579⟩,⟨⟨Z613,Z3925,Z613,Z613⟩,Z1277,(R Z1900 u69 69),Z2753⟩,⟨⟨Z784,Z4005,Z784,Z784⟩,Z1468,Z2063,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2910,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z849,(R Z4029 u124 124),Z849,Z849⟩,Z1497,Z2158⟩,⟨⟨(R u71 Z312 71),Z3386,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z4121,Z999,Z999⟩,Z1624,(R u127 Z2416 127)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3706,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u71 Z1150 71),(R (R Z1797 u107 107) u115 115),Z2647⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3953,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z1958,Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z4050,Z878,Z878⟩,Z1519,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R u1 Z377 1),Z3469,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,Z4143,Z1035,Z1035⟩,(R u1 Z1650 1),Z2466⟩,⟨⟨Z564,Z3868,Z564,Z564⟩,Z1186,Z1837,Z2663⟩,⟨⟨(R u71 Z714 71),Z3971,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1389,(R u71 Z1999 71),Z2800⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u127 Z3299 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z909 27),Z4082,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u27 Z1539 27),(R u110 Z2358 110)⟩,⟨⟨Z433,Z3546,Z433,Z433⟩,(R u6 Z1071 6),Z1705,(R u57 Z2505 57)⟩,⟨⟨Z586,Z3913,Z586,Z586⟩,(R u57 (R u27 Z1220 27) 57),Z1869,Z2706⟩,⟨⟨Z752,Z3991,Z752,Z752⟩,Z1429,Z2034,Z2835⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3327,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u148 148),Z4102,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1595,(R u110 Z2378 110)⟩,⟨⟨Z468,Z3642,Z468,Z468⟩,Z1105,Z1741,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z622,Z3931,Z622,Z622⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1909 6),Z2757⟩,⟨⟨Z791,(R Z4009 u124 124),Z791,Z791⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2074 57),(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2928 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z4035,Z856,Z856⟩,Z1505,Z2183⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3413,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,(R Z4127 u107 107),Z1003,Z1003⟩,Z1629,(R Z2430 u107 107)⟩,⟨⟨Z529,Z3757,Z529,Z529⟩,(R u71 Z1156 71),Z1806,(R u51 Z2651 51)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3957,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u27 Z1377 27),(R u7 Z1968 7),Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u127 Z3245 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z886,Z4054,Z886,Z886⟩,Z1525,Z2289⟩,⟨⟨(R u1 Z385 1),Z3475,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z4149,Z1043,Z1043⟩,(R Z1661 u161 161),(R u110 Z2474 110)⟩,⟨⟨Z568,Z3899,Z568,Z568⟩,Z1193,Z1842,Z2667⟩,⟨⟨(R u71 Z723 71),Z3975,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1393,(R u71 Z2004 71),Z2804⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3306,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z925,(R Z4087 u124 124),Z925,Z925⟩,(R Z1558 u63 63),(R u110 Z2362 110)⟩,⟨⟨Z442,Z3551,Z442,Z442⟩,(R u6 Z1077 6),Z1716,Z2548⟩,⟨⟨Z596,Z3917,Z596,Z596⟩,(R u57 (R u27 Z1229 27) 57),Z1881,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z761,(R Z3995 u107 107),Z761,Z761⟩,(R Z1449 u157 157),Z2043,(R u127 Z2846 127)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3353,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,Z4106,Z986,Z986⟩,(R (R Z1610 u64 64) u160 160),Z2382⟩,⟨⟨Z474,Z3651,Z474,Z474⟩,(R u7 Z1118 7),Z1746,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z630 u69 69),Z3935,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1312,(R u6 Z1921 6),Z2761⟩,⟨⟨(R u1 Z800 1),Z4015,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1483,(R u57 Z2081 57),Z2891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2902,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z814 u145 145),Z4021,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1488,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 Z301 71),Z3375,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z991,(R Z4113 u107 107),Z991,Z991⟩,Z1615,Z2389⟩,⟨⟨(R u27 Z486 27),Z3668,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u7 Z1129 7),(R u51 Z1754 51),(R u51 Z2613 51)⟩,⟨⟨(R u6 Z641 6),Z3942,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1321 u122 122),(R u70 Z1941 70),Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z868,Z4040,Z868,Z868⟩,Z1511,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3424,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1022,Z4133,Z1022,Z1022⟩,Z1637,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3820,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1170,(R (R Z1825 u44 44) u164 164),(R u51 Z2656 51)⟩,⟨⟨(R u7 Z694 7),Z3962,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1382 27),(R u7 Z1977 7),Z2790⟩⟩,⟨⟨⟨Z162,(R u127 (R u123 Z3256 123) 127),Z162,Z162⟩,⟨Z896,(R Z4060 u124 124),Z896,Z896⟩,Z1531,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3496,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1054 u69 69),Z4160,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z574,Z3904,Z574,Z574⟩,Z1202,Z1849,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z735,Z3982,Z735,Z735⟩,Z1415,Z2016,Z2810⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3319,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z4093,Z952,Z952⟩,(R u127 Z1570 127),(R u110 Z2368 110)⟩,⟨⟨Z451,Z3611,Z451,Z451⟩,(R u70 Z1093 70),Z1724,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z609,Z3922,Z609,Z609⟩,Z1269,Z1890,(R Z2750 u125 125)⟩,⟨⟨Z777,Z4000,Z777,Z777⟩,(R (R Z1454 u61 61) u157 157),Z2054,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2907,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z4025,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1493,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),Z3382,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z996,Z4118,Z996,Z996⟩,Z1620,(R Z2408 u63 63)⟩,⟨⟨Z496,Z3691,Z496,Z496⟩,(R u71 Z1144 71),Z1768,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R u70 Z661 70),Z3948,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u110 (R u70 Z1949 70) 110),Z2776⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u110 Z3198 110),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,(R Z4045 u124 124),Z873,Z873⟩,Z1516,Z2264⟩,⟨⟨(R u1 Z370 1),Z3443,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1031,Z4138,Z1031,Z1031⟩,(R u1 Z1644 1),(R u110 Z2463 110)⟩,⟨⟨Z559,Z3825,Z559,Z559⟩,Z1178,Z1831,Z2660⟩,⟨⟨(R u7 Z703 7),Z3966,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1386,(R u71 Z1993 71),Z2794⟩⟩,⟨⟨⟨Z188,(R u127 Z3293 127),Z188,Z188⟩,⟨(R u27 Z903 27),Z4079,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1535 27),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z427,Z3522,Z427,Z427⟩,(R u6 Z1063 6),Z1699,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z578,Z3908,Z578,Z578⟩,Z1212,Z1854,Z2700⟩,⟨⟨Z746,Z3988,Z746,Z746⟩,(R (R Z1425 u91 91) u124 124),Z2025,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3323,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z963,Z4098,Z963,Z963⟩,Z1587,(R u110 Z2374 110)⟩,⟨⟨Z460,Z3635,Z460,Z460⟩,(R u70 Z1100 70),Z1731,Z2580⟩,⟨⟨Z616,Z3926,Z616,Z616⟩,Z1281,(R Z1901 u69 69),Z2754⟩,⟨⟨Z786,Z4006,Z786,Z786⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2067 57),(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2911,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z850,Z4030,Z850,Z850⟩,Z1499,(R u110 Z2161 110)⟩,⟨⟨(R u71 Z313 71),Z3388,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,(R Z4123 u107 107),Z1000,Z1000⟩,Z1626,(R u127 Z2418 127)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3750,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u71 Z1152 71),(R (R Z1798 u107 107) u115 115),(R u51 Z2648 51)⟩,⟨⟨(R u70 Z670 70),Z3954,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u7 Z1962 7),Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u127 (R u123 Z3242 123) 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,Z4051,Z880,Z880⟩,Z1520,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R u1 Z379 1),Z3470,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,(R Z4144 u124 124),Z1037,Z1037⟩,(R u1 Z1653 1),Z2470⟩,⟨⟨Z565,Z3896,Z565,Z565⟩,Z1187,Z1838,Z2664⟩,⟨⟨(R u71 Z717 71),Z3972,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1390,(R u71 Z2000 71),Z2801⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u127 Z3300 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u51 Z911 51),Z4083,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u27 Z1540 27),(R u110 Z2359 110)⟩,⟨⟨Z434,Z3547,Z434,Z434⟩,(R u6 Z1073 6),Z1707,(R u57 Z2506 57)⟩,⟨⟨Z590,Z3914,Z590,Z590⟩,(R u57 Z1223 57),(R Z1874 u5 5),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z755,Z3992,Z755,Z755⟩,Z1430,Z2038,Z2836⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3328,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u148 148),(R Z4103 u107 107),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1599,(R u110 Z2379 110)⟩,⟨⟨Z469,Z3644,Z469,Z469⟩,Z1110,Z1742,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z625,Z3932,Z625,Z625⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1912 6),Z2758⟩,⟨⟨Z792,(R Z4010 u124 124),Z792,Z792⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2076 57),Z2886⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z35,Z35⟩,⟨Z858,Z4036,Z858,Z858⟩,Z1506,Z2185⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3415,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,(R Z4128 u107 107),Z1004,Z1004⟩,Z1633,Z2435⟩,⟨⟨Z532,Z3813,Z532,Z532⟩,Z1158,Z1812,(R u51 Z2652 51)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3958,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u27 Z1378 27),(R u7 Z1971 7),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u127 Z3246 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z889,Z4055,Z889,Z889⟩,Z1526,(R (R (R Z2297 u46 46) u61 61) u173 173)⟩,⟨⟨(R Z391 u137 137),Z3488,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1045,(R Z4150 u124 124),Z1045,Z1045⟩,(R u65 Z1670 65),(R u110 Z2476 110)⟩,⟨⟨Z569,Z3900,Z569,Z569⟩,Z1194,Z1843,Z2685⟩,⟨⟨(R u71 Z726 71),Z3976,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1394,Z2005,Z2805⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3310,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z4088,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1562,(R u110 Z2363 110)⟩,⟨⟨Z443,Z3602,Z443,Z443⟩,(R Z1079 u150 150),Z1718,Z2551⟩,⟨⟨Z599,Z3918,Z599,Z599⟩,(R u57 (R u27 Z1231 27) 57),Z1883,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z768,(R Z3996 u107 107),Z768,Z768⟩,(R (R Z1450 u61 61) u157 157),Z2045,(R u127 Z2847 127)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3355,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z987,Z4108,Z987,Z987⟩,(R (R Z1611 u64 64) u160 160),Z2383⟩,⟨⟨(R u27 Z477 27),Z3661,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u7 Z1120 7),Z1748,(R u51 Z2604 51)⟩,⟨⟨(R Z631 u69 69),Z3936,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1924 6),Z2762⟩,⟨⟨(R u1 Z802 1),Z4016,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1484,(R u57 Z2083 57),Z2892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),(R Z4022 u107 107),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1490,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 Z302 71),Z3376,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z4114,Z992,Z992⟩,Z1616,Z2393⟩,⟨⟨Z487,Z3670,Z487,Z487⟩,(R u7 Z1130 7),(R u51 Z1758 51),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z3944,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1334 27),(R u70 Z1944 70),Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3182 u46 46) u61 61) u64 64) u190 190),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z870,Z4041,Z870,Z870⟩,Z1512,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3425,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1025 u5 5),Z4135,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1638,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3821,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1172,Z1828,(R u51 Z2657 51)⟩,⟨⟨(R u7 Z695 7),Z3963,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1383 27),(R u7 Z1978 7),Z2791⟩⟩,⟨⟨⟨Z163,(R u127 Z3257 127),Z163,Z163⟩,⟨Z898,Z4061,Z898,Z898⟩,Z1532,(R u110 Z2304 110)⟩,⟨⟨Z421,Z3517,Z421,Z421⟩,⟨(R Z1056 u69 69),(R Z4162 u124 124),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1695,(R u57 Z2493 57)⟩,⟨⟨Z575,Z3905,Z575,Z575⟩,Z1204,Z1850,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z739,Z3983,Z739,Z739⟩,Z1418,Z2019,(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3320,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z4094,Z954,Z954⟩,(R u127 Z1575 127),(R u110 Z2369 110)⟩,⟨⟨Z453,Z3613,Z453,Z453⟩,(R u70 Z1095 70),Z1725,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z610,Z3923,Z610,Z610⟩,Z1274,Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z778,Z4001,Z778,Z778⟩,Z1457,Z2059,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2908,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z4027,Z845,Z845⟩,Z1494,(R u110 Z2154 110)⟩,⟨⟨(R u71 Z310 71),Z3384,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z997,Z4119,Z997,Z997⟩,Z1621,Z2410⟩,⟨⟨Z501,Z3692,Z501,Z501⟩,(R u71 Z1146 71),Z1773,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3951,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u70 Z1950 70),Z2777⟩⟩,⟨⟨⟨Z88,(R u110 Z3200 110),Z88,Z88⟩,⟨Z875,Z4046,Z875,Z875⟩,Z1517,Z2267⟩,⟨⟨(R u1 Z373 1),Z3445,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z4140,Z1032,Z1032⟩,(R u1 Z1647 1),(R u110 Z2464 110)⟩,⟨⟨Z561,Z3854,Z561,Z561⟩,Z1181,Z1833,Z2661⟩,⟨⟨(R u7 Z704 7),Z3969,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1387,(R u71 Z1994 71),Z2796⟩⟩,⟨⟨⟨Z189,(R u127 Z3294 127),Z189,Z189⟩,⟨(R u51 Z905 51),(R Z4080 u107 107),(R u51 Z905 51),(R u51 Z905 51)⟩,Z1536,(R u110 Z2356 110)⟩,⟨⟨Z428,Z3524,Z428,Z428⟩,(R u6 Z1067 6),Z1701,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z579,Z3911,Z579,Z579⟩,Z1213,Z1860,Z2703⟩,⟨⟨Z749,Z3989,Z749,Z749⟩,(R (R Z1426 u91 91) u124 124),Z2028,(R Z2830 u63 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3325,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u148 148),(R Z4099 u124 124),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1589,(R u110 Z2376 110)⟩,⟨⟨Z463,Z3639,Z463,Z463⟩,(R u70 Z1102 70),Z1733,Z2583⟩,⟨⟨Z618,Z3929,Z618,Z618⟩,Z1286,(R Z1903 u69 69),Z2755⟩,⟨⟨Z787,Z4007,Z787,Z787⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2070 57),(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2926 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z852,Z4032,Z852,Z852⟩,Z1500,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3390,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,(R Z4124 u107 107),Z1001,Z1001⟩,Z1627,(R u127 Z2422 127)⟩,⟨⟨Z527,Z3754,Z527,Z527⟩,(R u71 Z1153 71),Z1799,(R u51 Z2649 51)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3955,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1375,(R u7 Z1965 7),Z2782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u127 (R u123 Z3243 123) 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z4052,Z882,Z882⟩,Z1522,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨(R u1 Z382 1),Z3471,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1039,Z4145,Z1039,Z1039⟩,(R u1 Z1655 1),Z2471⟩,⟨⟨Z566,Z3897,Z566,Z566⟩,Z1190,Z1839,Z2665⟩,⟨⟨(R u71 Z720 71),(R Z3973 u124 124),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1391,(R u71 Z2002 71),Z2802⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3304,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4085,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u27 Z1545 27),(R u110 Z2360 110)⟩,⟨⟨Z437,Z3548,Z437,Z437⟩,(R u6 Z1074 6),Z1710,Z2541⟩,⟨⟨Z592,Z3915,Z592,Z592⟩,(R u57 Z1225 57),(R Z1875 u5 5),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z758,Z3993,Z758,Z758⟩,Z1431,Z2040,(R u127 Z2840 127)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3351,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z4104,Z981,Z981⟩,Z1601,(R u110 Z2380 110)⟩,⟨⟨Z472,Z3645,Z472,Z472⟩,(R u7 Z1113 7),Z1744,(R Z2590 u113 113)⟩,⟨⟨(R Z627 u69 69),(R Z3933 u124 124),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1915 6),Z2759⟩,⟨⟨(R u1 Z795 1),Z4011,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,(R u57 Z2078 57),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3158,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z4037,Z860,Z860⟩,Z1508,Z2188⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3417,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1008,(R (R Z4129 u107 107) u124 124),Z1008,Z1008⟩,Z1634,Z2444⟩,⟨⟨Z538,Z3816,Z538,Z538⟩,Z1163,(R (R Z1820 u44 44) u164 164),(R u51 Z2653 51)⟩,⟨⟨Z686,(R Z3959 u107 107),Z686,Z686⟩,(R u27 Z1379 27),(R u7 Z1973 7),Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u127 Z3247 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z892,Z4056,Z892,Z892⟩,Z1528,(R (R (R Z2299 u46 46) u61 61) u173 173)⟩,⟨⟨(R u65 Z396 65),Z3489,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z4151,Z1048,Z1048⟩,(R u65 Z1673 65),(R u110 Z2477 110)⟩,⟨⟨Z570,Z3901,Z570,Z570⟩,Z1196,Z1846,Z2686⟩,⟨⟨(R u71 Z729 71),Z3979,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1395,Z2011,Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3316 u124 124),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z4090,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1563,(R u110 Z2365 110)⟩,⟨⟨Z446,Z3603,Z446,Z446⟩,(R u70 Z1086 70),Z1720,Z2560⟩,⟨⟨(R Z601 u5 5),(R Z3919 u107 107),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 (R u27 Z1232 27) 57),Z1884,Z2736⟩,⟨⟨Z771,Z3997,Z771,Z771⟩,(R (R Z1451 u61 61) u157 157),Z2048,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3357,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z988,Z4109,Z988,Z988⟩,(R (R Z1612 u64 64) u160 160),Z2384⟩,⟨⟨(R u27 Z480 27),Z3663,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u7 Z1122 7),(R u51 Z1749 51),(R u51 Z2606 51)⟩,⟨⟨Z633,Z3939,Z633,Z633⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1935 70),Z2764⟩,⟨⟨(R u1 Z804 1),Z4018,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,Z2086,Z2896⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466175 ok2466175)
