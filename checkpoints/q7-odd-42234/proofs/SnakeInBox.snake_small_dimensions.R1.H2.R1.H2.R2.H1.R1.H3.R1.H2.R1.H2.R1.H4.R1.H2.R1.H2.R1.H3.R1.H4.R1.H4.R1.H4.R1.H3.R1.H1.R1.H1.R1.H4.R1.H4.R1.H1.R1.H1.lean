import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2312438 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128653061865496) (lf 286739) (lf 286739)) (lf 4094009387) (lf 127008023060679) (lf 9445746396616225063072)) (node (node (lf 100615582834835) (lf 128657222615126) (lf 100615582834835) (lf 100615582834835)) (lf 32989107224596) (lf 14027432133) (lf 7181459499)) (node (lf 8117414157133615939732) (lf 4362575931) (lf 122060287959190) (lf 70377267904606)) (node (lf 125355869642914) (lf 4722659250934311747632) (lf 8389369885) (lf 3227927))) (node (node (node (lf 630829) (lf 138549740404776) (lf 630829) (lf 630829)) (lf 4228259887) (lf 3837319128084159971336) (lf 468429893160960036)) (node (node (lf 3246879176145877778452) (lf 136354475212896) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 1515577) (lf 16040730831) (lf 1639368545190641708)) (node (lf 14966579355) (lf 106115557187741) (lf 8120967257) (lf 70927023841345)) (node (lf 127005875314855) (lf 9445602264933595545776) (lf 53332690001999) (lf 3309863))) (node (node (node (lf 3422724115) (lf 109963645616186) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 8560262138234951729288) (lf 130857454854310)) (node (node (lf 50031738724379) (lf 139653681234026) (lf 50031738724379) (lf 50031738724379)) (lf 35737953443865) (lf 123159329751244) (lf 140203773452463)) (node (lf 123708011454623) (lf 35738356211743) (lf 136904298930329) (lf 141304224555201)) (node (lf 97318121824393) (lf 13624729795) (lf 140202833862875) (lf 3162439))) (node (node (node (lf 237589) (lf 1572928) (lf 237589) (lf 237589)) (lf 483379) (lf 129207314800843) (lf 128108608659657)) (node (lf 2214830107) (lf 1531963) (lf 50583441129492) (lf 17249018073)) (node (lf 11476967587) (lf 106115691372703) (lf 122060556427418) (lf 3211529)) (node (lf 10994736874783114616866) (lf 125358017388738) (lf 9371954918370892693662) (lf 3342701)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 127008023109831) (lf 6778806307)) (node (node (lf 118209782161559) (lf 139652339056726) (lf 118209782161559) (lf 118209782161559)) (lf 34638307581975) (lf 1695823) (lf 15973834954)) (node (lf 6375612447) (lf 4094124077) (lf 1777753) (lf 69826371108926)) (node (lf 30239724216359) (lf 106115691421881) (lf 123709890977949) (lf 3195163))) (node (node (node (lf 1679533) (lf 109963377180726) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 110514274869385) (lf 127558718357668)) (node (node (lf 88520954929289) (lf 128658162139236) (lf 88520954929289) (lf 88520954929289)) (lf 8120639543) (lf 14966972615) (lf 61030076833839)) (node (lf 8191210140627843104918) (lf 139101174472877) (lf 8120901657) (lf 70926889590881)) (node (lf 127005875364007) (lf 9445602263833815416992) (lf 69825498701855) (lf 3309867))) (node (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 58829979623499) (lf 130857387475110)) (node (node (lf 102815008792731) (lf 138555109113976) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719529) (lf 680003) (lf 1144045712696787118)) (node (lf 864779649745649816) (lf 69823216705591) (lf 1117015867454455960) (lf 1157564759124213952)) (node (lf 128104984289445) (lf 5167947843) (lf 123710025162911) (lf 3195211))) (node (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 1053962173398221003) (lf 128108608430249)) (node (lf 6241394717) (lf 279256166205571098) (lf 1761367) (lf 16711884985)) (node (lf 2751766563) (lf 105015911309487) (lf 6510321755) (lf 3195149)) (node (lf 129204227498147) (lf 47834058006599) (lf 4722803383716721393696) (lf 3187075)))) (node (node (node (node (lf 40134926082057) (lf 117659019165736) (lf 40134926082057) (lf 40134926082057)) (lf 11611234469) (lf 1035945575865442498) (lf 7181459523)) (node (node (lf 118209782210711) (lf 1785946) (lf 118209782210711) (lf 118209782210711)) (lf 279253966913847318) (lf 6375989323) (lf 130857655943338)) (node (lf 6375596055) (lf 4362575917) (lf 5973401625) (lf 140754603065566)) (node (lf 56628540203047) (lf 141300197744817) (lf 139103322218653) (lf 3211553))) (node (node (node (lf 148439304618014) (lf 125356540198966) (lf 148439304618014) (lf 148439304618014)) (lf 11879702699) (lf 119310502125705) (lf 495453140528414758)) (node (node (lf 119309428007063) (lf 139653278580836) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136297) (lf 53331750412361) (lf 69826438291503)) (node (lf 53328528777241) (lf 1135012671898730652) (lf 123709622509769) (lf 141304359002361)) (node (lf 1384489) (lf 6644342851) (lf 69825364451407) (lf 3244351))) (node (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 97318524526761) (lf 12175328519692063703115) (lf 57731273498665)) (node (lf 120409073885339) (lf 136901614297257) (lf 5839151123) (lf 679987)) (node (lf 1335331) (lf 69823216672799) (lf 423388948615282714) (lf 3187075)) (node (lf 8560118009301034123428) (lf 6778626117) (lf 140202699612375) (lf 3342673))) (node (node (node (lf 47830836387863) (lf 128656283091016) (lf 47830836387863) (lf 47830836387863)) (lf 4094058517) (lf 6241787981) (lf 136904835670185)) (node (lf 10805813403) (lf 103916399583387) (lf 47834326425623) (lf 70377133539388)) (node (lf 6778331173) (lf 140200551866527) (lf 6241869853) (lf 3326221)) (node (lf 129205167055019) (lf 56630687948871) (lf 123710025113761) (lf 102264782405656)))) (node (node (node (node (lf 110512261243017) (lf 126455112319016) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 48933703852103) (lf 6778806341)) (node (node (lf 963870386419851410) (lf 125359358771296) (lf 963870386419851410) (lf 963870386419851410)) (lf 104465954168982) (lf 7449862223) (lf 8389484621)) (node (lf 12819112095) (lf 8389107757) (lf 66526426882121) (lf 140203706269886)) (node (lf 100616656707747) (lf 141300197695665) (lf 53332690034775) (lf 3227941))) (node (node (node (lf 13825851550) (lf 136351656640566) (lf 13825851550) (lf 13825851550)) (lf 11745452199) (lf 128107668971721) (lf 131407277777095)) (node (node (lf 7969822186296669536392) (lf 138553901154406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120705081) (lf 114912858317001) (lf 131407411994799)) (node (lf 10625756950164884652056) (lf 35738356244535) (lf 119311441666201) (lf 141304358969537)) (node (lf 3837174991453258285064) (lf 6644392003) (lf 105784551419033653416149022) (lf 3178821))) (node (node (node (lf 172051) (lf 123158187999296) (lf 172051) (lf 172051)) (lf 97318457409704) (lf 129206375243971) (lf 66527500738601)) (node (lf 120409073868947) (lf 136902151184537) (lf 5570600981) (lf 2072805)) (node (lf 2886000675) (lf 106115691405487) (lf 121510733373595) (lf 3260675)) (node (lf 8560118009301034107016) (lf 125907840344261) (lf 140202699579599) (lf 3318163))) (node (node (node (lf 10256632915856673923090) (lf 119861129461846) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 32989107339300) (lf 761933) (lf 1117020816129196200)) (node (lf 10805813397) (lf 855787295844155546) (lf 423386749323493398) (lf 16980353213)) (node (lf 125905424130211) (lf 9371810785588751483038) (lf 6510321693) (lf 3260687)) (node (lf 1053944579064430763) (lf 118210990497987) (lf 8302034753247350751392) (lf 119856968712216))))) (node (node (node (node (node (lf 548883) (lf 1245208) (lf 548883) (lf 548883)) (lf 368683) (lf 118211393151171) (lf 6913040483)) (node (node (lf 118207768879251) (lf 1753174) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 14832771277) (lf 61030076801067)) (node (lf 1302559) (lf 35738222026797) (lf 118761685827734) (lf 70377267904574)) (node (lf 125355869667493) (lf 4722659250934311747616) (lf 105181121531399715726917660) (lf 3277079))) (node (node (node (lf 147339658756124) (lf 139649252048936) (lf 147339658756124) (lf 147339658756124)) (lf 7449485359) (lf 3837319128084159954952) (lf 15638241477)) (node (node (lf 3246879172297385738248) (lf 138553498501216) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 4362543159) (lf 13893198023) (lf 1639378441197944876)) (node (lf 12819095703) (lf 139101174472891) (lf 6510288921) (lf 70927023808609)) (node (lf 100617059360931) (lf 9445602264933595545760) (lf 69825498701911) (lf 3162411))) (node (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 8560262142083443769480) (lf 1071984270166769830)) (node (node (lf 50031738707987) (lf 2031736) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023593) (lf 123159329751240) (lf 1144045712696983758)) (node (lf 123705863938201) (lf 69823350956087) (lf 136903761928345) (lf 141303956119745)) (node (lf 128104984289447) (lf 111063963566275) (lf 123710025195679) (lf 3211591))) (node (node (node (lf 86321931657363) (lf 136352327729216) (lf 86321931657363) (lf 86321931657363)) (lf 417827) (lf 129207314768067) (lf 128108608659625)) (node (lf 1946378261) (lf 2287666513556575436826) (lf 48384015106068) (lf 17249018041)) (node (lf 11476983971) (lf 140200686117047) (lf 120960977551514) (lf 3227913)) (node (lf 102816082665643) (lf 125358017413317) (lf 1843297) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 102265856147496) (lf 1597587) (lf 1597587)) (lf 368677) (lf 963883583378350274) (lf 7181492323)) (node (node (lf 100615985488019) (lf 123159932829786) (lf 100615985488019) (lf 100615985488019)) (lf 279253966913945638) (lf 5436465223) (lf 15973834922)) (node (lf 4228112411) (lf 4094124061) (lf 6510288983) (lf 141304358887647)) (node (lf 56628003282983) (lf 106115691421857) (lf 139103053766861) (lf 3244315))) (node (node (node (lf 13691617436) (lf 117659958689846) (lf 13691617436) (lf 13691617436)) (lf 4228243495) (lf 128107132035271) (lf 1892455)) (node (node (lf 119307817394327) (lf 1867876) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558569) (lf 16040714439) (lf 69826438324303)) (node (lf 1318945) (lf 139101174472861) (lf 66526963769417) (lf 70926889590849)) (node (lf 819750800968704162) (lf 1597507) (lf 52232909938767) (lf 3178801))) (node (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 58829979607107) (lf 1908841)) (node (node (lf 120407194837147) (lf 139654620758136) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719513) (lf 679955) (lf 1144045712428351662)) (node (lf 1008894837821505688) (lf 69823216705583) (lf 1794139) (lf 1157564758855778496)) (node (lf 128105521160357) (lf 6778560579) (lf 140202833862863) (lf 3244363))) (node (node (node (lf 30238247673875) (lf 123158724870216) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 1679437) (lf 136904835899593)) (node (lf 4093878293) (lf 270248416591036442) (lf 48934106587159) (lf 141303956185305)) (node (lf 3020202019) (lf 105015911309471) (lf 68725987057755) (lf 3244301)) (node (lf 129205167038635) (lf 56630151028807) (lf 4722803383716721328160) (lf 3219847)))) (node (node (node (node (lf 145138219417609) (lf 119858042454056) (lf 145138219417609) (lf 145138219417609)) (lf 12684992683) (lf 1646665) (lf 7181459491)) (node (node (lf 819742003801809042) (lf 136354072559706) (lf 819742003801809042) (lf 819742003801809042)) (lf 101717107859607) (lf 7449731147) (lf 8389484645)) (node (lf 6375858207) (lf 4362575901) (lf 53332287348809) (lf 140754603065534)) (node (lf 10846928735012546469922) (lf 141300197744801) (lf 1135028616763637916) (lf 3277089))) (node (node (node (lf 1433759) (lf 126456051843126) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 128107132035269) (lf 468430992672604198)) (node (node (lf 119309428007061) (lf 128658296356966) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136281) (lf 53331750395977) (lf 13503516619794991923246)) (node (lf 53330676293661) (lf 1135011022429847708) (lf 136904298930391) (lf 141304359002337)) (node (lf 57727649128487) (lf 5033746499) (lf 69825364451359) (lf 3277119))) (node (node (node (lf 1677893651) (lf 139650460008506) (lf 1677893651) (lf 1677893651)) (lf 106114751783085) (lf 120410416455883) (lf 66527500755017)) (node (lf 102815008776339) (lf 136901614297241) (lf 6107586627) (lf 6577340466)) (node (lf 2617548835) (lf 96111964126363120197550110) (lf 414381199000682522) (lf 3195139)) (node (lf 8560081976655523119240) (lf 11953940561512800755778) (lf 122610245099679) (lf 3277149))) (node (node (node (lf 47832447000599) (lf 1638472) (lf 47832447000599) (lf 47832447000599)) (lf 3422855189) (lf 663629) (lf 1117020816129425608)) (node (lf 10537361557) (lf 105015911211163) (lf 423386749323591750) (lf 17249050845)) (node (lf 6778363941) (lf 140200551833775) (lf 68725718605853) (lf 3162383)) (node (lf 129205167022243) (lf 12027664488512367419458) (lf 141302345474265) (lf 105563317338136)))) (node (node (node (node (lf 11275534473) (lf 128654135607336) (lf 11275534473) (lf 11275534473)) (lf 846773498580123812) (lf 57729259970569) (lf 6778806309)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 101167352037526) (lf 14027448523) (lf 8389484589)) (node (lf 14966595743) (lf 8389107741) (lf 48934106505241) (lf 2105473)) (node (lf 127004935774371) (lf 141300197695649) (lf 53332690034767) (lf 3309861))) (node (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 8560262142083443769540) (lf 131407277777063)) (node (node (lf 7969822190145161576584) (lf 139653412798566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825541145) (lf 123709085573321) (lf 140203773485263)) (node (lf 10625756967207516225564) (lf 35738356244511) (lf 136903762043033) (lf 141304358772929)) (node (lf 3837174995301750325256) (lf 3615931174303144902723) (lf 105785658228184424664121374) (lf 3195205))) (node (node (node (lf 1946361877) (lf 125357211287616) (lf 1946361877) (lf 1946361877)) (lf 105564995961004) (lf 129207314784459) (lf 57731139051561)) (node (lf 837756402579759250) (lf 136901614182553) (lf 5973254165) (lf 16913465572)) (node (lf 3422871587) (lf 106115691405471) (lf 122610245001371) (lf 3326211)) (node (lf 1400875) (lf 112163609419970) (lf 140202699579551) (lf 3342687))) (node (node (node (lf 10256777031044749778962) (lf 123159664394326) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 32989107339284) (lf 14027432139) (lf 1117020815994978472)) (node (lf 12684861589) (lf 103366643761306) (lf 423386199232135190) (lf 140754468700348)) (node (lf 125905692565667) (lf 9371810785588483047582) (lf 68725987057741) (lf 3293455)) (node (lf 1053944579064422562) (lf 127007083520195) (lf 9445746397716005191840) (lf 123155503644696))))) (node (node (node (node (node (lf 548899) (lf 136349643374616) (lf 548899) (lf 548899)) (lf 3288703013) (lf 127007486173379) (lf 7181475939)) (node (node (lf 100615985504407) (lf 136353804124246) (lf 100615985504407) (lf 100615985504407)) (lf 34638307680279) (lf 14832738501) (lf 495454789460115498)) (node (lf 2214846487) (lf 35738222026781) (lf 999917878962077846) (lf 70377267773502)) (node (lf 1368103) (lf 4722659250934043246624) (lf 123709890977997) (lf 3326231))) (node (node (node (lf 1417373) (lf 102266795671606) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 119310502125765) (lf 15638241445)) (node (node (lf 3246879176145877778440) (lf 139653010145376) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3825655849) (lf 14966972619) (lf 1957999)) (node (lf 14966579351) (lf 139100906021037) (lf 8120901705) (lf 70927023808577)) (node (lf 127005338427555) (lf 9445602264933595480224) (lf 53332690001951) (lf 3195179))) (node (node (node (lf 5570224147) (lf 123157785346106) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715651750) (lf 8560262142083443753096) (lf 127558852591782)) (node (node (lf 10404224882845128286226) (lf 2064508) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023577) (lf 712787) (lf 1144045712696983726)) (node (lf 123708011454621) (lf 69823350956079) (lf 1117015867454570696) (lf 1157564759124410592)) (node (lf 128105521160359) (lf 1613893) (lf 123710025162959) (lf 3227975))) (node (node (node (lf 10470203538) (lf 138551351017536) (lf 10470203538) (lf 10470203538)) (lf 417811) (lf 981897982156300482) (lf 136904835915977)) (node (lf 2214830101) (lf 279256166205636650) (lf 50583038361620) (lf 16712016089)) (node (lf 93469629776035) (lf 140200686117039) (lf 122060489179290) (lf 3326217)) (node (lf 129204361732267) (lf 1630279) (lf 53332555735073) (lf 3309935)))) (node (node (node (node (lf 1597603) (lf 105564391079976) (lf 1597603) (lf 1597603)) (lf 499757) (lf 1035941177416278210) (lf 6913024067)) (node (node (lf 118208171532435) (lf 126458467762266) (lf 118208171532435) (lf 118208171532435)) (lf 279253966913945622) (lf 6376005711) (lf 130857655943338)) (node (lf 6375596059) (lf 8389107771) (lf 5973401673) (lf 141304358887615)) (node (lf 56628540153895) (lf 141300197744829) (lf 139103053766813) (lf 3277083))) (node (node (node (lf 647199) (lf 119858981978166) (lf 647199) (lf 647199)) (lf 7449468967) (lf 114912455614601) (lf 61029808136231)) (node (node (lf 101715094462601) (lf 136354743648356) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023607) (lf 16040845519) (lf 69826438324271)) (node (lf 53328528793625) (lf 864795044787617948) (lf 66526963769369) (lf 70926889394241)) (node (lf 1035923583082487970) (lf 4765294659) (lf 69825364451415) (lf 3211569))) (node (node (node (lf 10403111059) (lf 1523770) (lf 10403111059) (lf 10403111059)) (lf 1369121227842879528) (lf 12175256455500821782594) (lf 66527500755045)) (node (node (lf 102814874558611) (lf 139654889193596) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184567) (lf 6107619411) (lf 811091)) (node (lf 1008911880453079196) (lf 69823216705567) (lf 51133398278171) (lf 1157563659344150720)) (node (lf 128104984289417) (lf 5167980613) (lf 140202833862815) (lf 3178833))) (node (node (node (lf 47830433718291) (lf 125357748158536) (lf 47830433718291) (lf 47830433718291)) (lf 3959840803) (lf 630859) (lf 136904835899561)) (node (lf 6241361941) (lf 279255615845777434) (lf 48934106488855) (lf 1153058409375531192)) (node (lf 6778298403) (lf 140200551866551) (lf 6241869901) (lf 3260685)) (node (lf 102816082649251) (lf 56630687899719) (lf 4722803383716452892704) (lf 92369177608216)))) (node (node (node (node (lf 145140366901257) (lf 123156577386536) (lf 145140366901257) (lf 145140366901257)) (lf 11879686309) (lf 44535120453701) (lf 106993846205060452603936802)) (node (node (lf 963857191877664914) (lf 138553095848026) (lf 963857191877664914) (lf 963857191877664914)) (lf 105015642742935) (lf 6375989319) (lf 7181475917)) (node (lf 10805829787) (lf 8389140541) (lf 66526963769431) (lf 140754602934462)) (node (lf 10847144907794660253730) (lf 141300197728441) (lf 1135030266232406172) (lf 3326241))) (node (node (node (lf 1695903) (lf 128655075131446) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 128107668906181) (lf 495453140528185382)) (node (node (lf 7969714099905612644488) (lf 1884262) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362543145) (lf 1513254010252525640) (lf 140203773485287)) (node (lf 53330676293657) (lf 1135012671898615964) (lf 123709622509721) (lf 141304359002305)) (node (lf 2066251531580122365960) (lf 5570617411) (lf 69825364418639) (lf 3309887))) (node (node (node (lf 1677893651) (lf 109964048269376) (lf 1677893651) (lf 1677893651)) (lf 106114751783081) (lf 129206509478091) (lf 66527500754985)) (node (lf 120407194820755) (lf 106115288604825) (lf 6107586579) (lf 2072825)) (node (lf 2885984291) (lf 96114251527134608856825886) (lf 122610379350219) (lf 3219847)) (node (lf 8560118005452542083208) (lf 112713432342723) (lf 140202699612367) (lf 3342685))) (node (node (node (lf 47832446984211) (lf 136352864600136) (lf 47832446984211) (lf 47832446984211)) (lf 3825508373) (lf 6241755205) (lf 1117020816129425576)) (node (lf 12684861595) (lf 104466222637226) (lf 423386749323591702) (lf 17249050813)) (node (lf 10773348923201055662114) (lf 140200551833759) (lf 6510321741) (lf 3211535)) (node (lf 837765199746654370) (lf 12027736546106405347394) (lf 141302345474209) (lf 109961363914776)))) (node (node (node (node (lf 13423018121) (lf 1376296) (lf 13423018121) (lf 13423018121)) (lf 1433647) (lf 3837319128084159971396) (lf 55531981545509)) (node (node (lf 18143619768341) (lf 128657893703776) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552431766) (lf 14027448519) (lf 8389435469)) (node (lf 10671579287) (lf 95509714830349899919622172) (lf 66526426882073) (lf 70927023841401)) (node (lf 100617059377319) (lf 141300197630113) (lf 69825498701915) (lf 3162407))) (node (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 7969930299079227113608) (lf 131407143297191)) (node (node (lf 7969822190145161560200) (lf 1917034) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639529) (lf 123709085556937) (lf 140203773485231)) (node (lf 106113677910169) (lf 69823350956091) (lf 136904298930377) (lf 141304224751841)) (node (lf 3837174995301750308872) (lf 13356277955) (lf 123710025195735) (lf 3227973))) (node (node (node (lf 1946361877) (lf 126456722931776) (lf 1946361877) (lf 1946361877)) (lf 105564995961000) (lf 120410416439491) (lf 66527500509225)) (node (lf 981871590655615122) (lf 1116994424628641944) (lf 6241689621) (lf 2039929)) (node (lf 6644129827) (lf 140200686117051) (lf 122060556427466) (lf 3350935)) (node (lf 58827831861283) (lf 1026932878649893058) (lf 8265145767599913156766) (lf 3309923))) (node (node (node (lf 10256777044239291965458) (lf 125358687682646) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 30789681315860) (lf 13758980293) (lf 1925227)) (node (lf 14832345237) (lf 104466155389082) (lf 122609976533143) (lf 2089087)) (node (lf 125905692598437) (lf 1581121) (lf 68725987057693) (lf 3326223)) (node (lf 1417261) (lf 118211393167559) (lf 9445746397716005126304) (lf 125354526933016))))) (node (node (node (node (node (lf 141841429446674) (lf 138548666662936) (lf 141841429446674) (lf 141841429446674)) (lf 401453) (lf 127008023044291) (lf 6778806339)) (node (node (lf 118208171548823) (lf 138552827412566) (lf 118208171548823) (lf 118208171548823)) (lf 30239992635415) (lf 990906280989769924) (lf 131407411765419)) (node (lf 4228128799) (lf 68723839311931) (lf 122060220711062) (lf 576530578674532414)) (node (lf 56627600613411) (lf 4722659249834531618848) (lf 139103322218715) (lf 3162395))) (node (node (node (lf 1679517) (lf 105565330604086) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 128106595147973) (lf 128108474179749)) (node (node (lf 3246879176145877762056) (lf 126459138850916) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3825655833) (lf 16040714443) (lf 69826438324327)) (node (lf 14966841503) (lf 139100906021021) (lf 5973286937) (lf 70927023611969)) (node (lf 127005875298467) (lf 9445602264933327044768) (lf 69825498701903) (lf 3244331))) (node (node (node (lf 3025491222364862709779) (lf 125356808634426) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1450033) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 10404368998033204142098) (lf 2080894) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279021593) (lf 745555) (lf 1076488969238724782)) (node (lf 123708011454617) (lf 69823350956063) (lf 1117015867454570648) (lf 1157564759124410560)) (node (lf 128104447402121) (lf 4899512387) (lf 140202833862871) (lf 3342663))) (node (node (node (lf 10470228117) (lf 139650862661696) (lf 10470228117) (lf 10470228117)) (lf 3959873587) (lf 1053955576194228418) (lf 136904835915945)) (node (lf 4093911069) (lf 279256166205636634) (lf 50583441014804) (lf 16712016057)) (node (lf 1351717) (lf 140200686117023) (lf 1810525) (lf 3178765)) (node (lf 102815948431523) (lf 47833655337027) (lf 4722803383716721393744) (lf 3252619)))) (node (node (node (node (lf 13020446866) (lf 109962437656616) (lf 13020446866) (lf 13020446866)) (lf 11879686315) (lf 1035945575865450695) (lf 6913024035)) (node (node (lf 118209782145171) (lf 128657491050586) (lf 118209782145171) (lf 118209782145171)) (lf 252231819058266134) (lf 7449747535) (lf 15772237994)) (node (lf 4228112407) (lf 68723570860077) (lf 8120901719) (lf 141304358756543)) (node (lf 56628540137507) (lf 141300197744825) (lf 139103322218701) (lf 3178785))) (node (node (node (lf 647215) (lf 123157516910646) (lf 647215) (lf 647215)) (lf 7449600047) (lf 128107668906183) (lf 495453140528414790)) (node (node (lf 119307280507017) (lf 138553766936676) (lf 119307280507017) (lf 119307280507017)) (lf 31339772715033) (lf 8781650092566125297862) (lf 69826438291535)) (node (lf 53330676293663) (lf 1135012671898730668) (lf 66526426767385) (lf 70926620958785)) (node (lf 1035927981531652258) (lf 5033730115) (lf 52232909938719) (lf 3277117))) (node (node (node (lf 84672462880915) (lf 136351925076026) (lf 84672462880915) (lf 84672462880915)) (lf 1369129474381430828) (lf 12175328513094859710530) (lf 57731273498697)) (node (lf 120407060603027) (lf 101717107875993) (lf 5839151171) (lf 811059)) (node (lf 1008911880453079192) (lf 69823216672815) (lf 423388948615282762) (lf 3162371)) (node (lf 6789194545579406164104) (lf 6778593349) (lf 122610245099727) (lf 3211601))) (node (node (node (lf 30238650343447) (lf 126457259802696) (lf 30238650343447) (lf 30238650343447)) (lf 3959840787) (lf 5436448837) (lf 128108474212521)) (node (lf 6241624093) (lf 105016045559963) (lf 52232641470535) (lf 2072701)) (node (lf 3020234789) (lf 140200551866543) (lf 8389369947) (lf 3293453)) (node (lf 129204361715875) (lf 56630687883331) (lf 4722803382616941264928) (lf 100065759117336)))) (node (node (node (node (lf 145140367032329) (lf 125355600674856) (lf 145140367032329) (lf 145140367032329)) (lf 12685025453) (lf 48933166964805) (lf 1876069)) (node (node (lf 963870386419859607) (lf 139652607492186) (lf 963870386419859607) (lf 963870386419859607)) (lf 104465954168998) (lf 7449731143) (lf 7181475885)) (node (lf 10805829783) (lf 68723839311901) (lf 53332287348761) (lf 1153061708313116862)) (node (lf 96218610196643) (lf 141300197728417) (lf 1826911) (lf 3178789))) (node (node (node (lf 1695919) (lf 1490998) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 128106595131529) (lf 495452590436827174)) (node (node (lf 7969822190145161576596) (lf 136354877866086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4362543129) (lf 1513262256791076940) (lf 131407411994831)) (node (lf 10625612834976808796184) (lf 1564735) (lf 136903762043081) (lf 141304358969569)) (node (lf 3837174995301750325284) (lf 6644359235) (lf 69825364418591) (lf 3350935))) (node (node (node (lf 1946329107) (lf 117660629778496) (lf 1946329107) (lf 1946329107)) (lf 106114751766697) (lf 120410282221763) (lf 66527500738633)) (node (lf 120409073901723) (lf 136902151184553) (lf 6241804309) (lf 2040037)) (node (lf 6644080675) (lf 106115691405495) (lf 122610379350171) (lf 3227907)) (node (lf 8560118009301034123400) (lf 125907571876035) (lf 140202699612319) (lf 3162463))) (node (node (node (lf 47832447049751) (lf 138551887888456) (lf 47832447049751) (lf 47832447049751)) (lf 4093943829) (lf 630853) (lf 1049465172316979368)) (node (lf 14832345243) (lf 104466222637210) (lf 396364601467912214) (lf 141304224522429)) (node (lf 95119098552483) (lf 7084410014100092207262) (lf 8389402717) (lf 3244303)) (node (lf 1053937981860438178) (lf 113812943986883) (lf 9445746397716005191888) (lf 117657945423896)))) (node (node (node (node (lf 13423149193) (lf 136350717116456) (lf 13423149193) (lf 13423149193)) (lf 3288719399) (lf 3837319124235667931144) (lf 6778560549)) (node (node (lf 18143619768329) (lf 1835104) (lf 18143619768329) (lf 18143619768329)) (lf 104465886920854) (lf 14966989007) (lf 8389435437)) (node (lf 12819095707) (lf 106115557187757) (lf 6510288969) (lf 70927023841377)) (node (lf 127005338443943) (lf 7121298999747529801888) (lf 53332690034719) (lf 3227943))) (node (node (node (lf 1812111379) (lf 105565599039546) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 8560226109437932765320) (lf 130857454854342)) (node (node (lf 1269787) (lf 138554169589866) (lf 1269787) (lf 1269787)) (lf 8120639513) (lf 114912791199944) (lf 140203773452495)) (node (lf 123705863954585) (lf 35738356211759) (lf 123709622395033) (lf 141304224751809)) (node (lf 128104447402149) (lf 13624713411) (lf 123710025195727) (lf 3342661))) (node (node (node (lf 204821) (lf 128655746220096) (lf 204821) (lf 204821)) (lf 450611) (lf 129206509461699) (lf 136904835916005)) (node (lf 1286173) (lf 1116998273120665752) (lf 50583441129540) (lf 17249018089)) (node (lf 11208532131) (lf 106115691372719) (lf 999920078253801626) (lf 3178761)) (node (lf 10994520702001000833058) (lf 125357748953282) (lf 9371954918371161129118) (lf 3309933))) (node (node (node (lf 87421443301523) (lf 126458199326806) (lf 87421443301523) (lf 87421443301523)) (lf 32988704571412) (lf 14832738507) (lf 7449960491)) (node (lf 14832607389) (lf 1548349) (lf 122060287959238) (lf 69826438225983)) (node (lf 94569275629730) (lf 35738356260897) (lf 8389369933) (lf 3211543)) (node (lf 3288703019) (lf 127007486189767) (lf 9445746397715736690848) (lf 126454038577176))))))
set_option maxRecDepth 524288 in
private def p2312438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29e251dc47d14752ad629984fe8f2f180c306860f0e9f001c0ba874f0fd21e5a559c20f04b52ac609a82b707052abe07f859500520cd2556c01901752aae0f584610d1d2aa62048648954f11843444aa588c21adc3444aa388c212ba550c2a712192a7e2008506953b006405e477581e20e8a3b4c57d0d5600c43ba87eb0ed21a6c34c802295370f5c1e14a9982420bda54bc1eb05e91dce3b98030952b170438a4a6187da2982500c3ed140115f62be8a9386361bc2548c22f045a0a2a547c351151b16a4382405b80b60c6c13d4a8b84be0aa4544c31b0de22a1e076827a8edf008c3ec876e950b13342794a8381fa17e2540c25f00e60a9c1474a7f87821a223a9c753000d1ef63f387bc94fb07c417a47bb8fd61eea53dc6710a861bb227cc6a50dfe13e2321c04b01e6019227cc4f907ca190a53cc161030129de0b182f494eb00642a180ba94e7063c307863094e319c429b86ec94df1a9c38048f3896a23cc0184a178b3a285a536c1f305e929ae2e8871894d30454078814a94c329843174a678ce21bb2532c45f0d11298e22f83c294c31b3427b4a5f84721a2a3e0c7e90f8129760d0829694b7099c1a482e694b323b4381833d104d295e0d3829e94ab0fb427c4a538afa1bc407385e894a30d44527c5b70e09146e039851b09ed16462c78591005527b62b4859d13d90e361ca838d052d0cb601380290659293628589de94970d84042829894931cb44e24a4786720a2a522c51f098e2782521c3750e292906130825f104928fe1ba85db0e2928f6301860511651dce3f4877294770efc2334a398b3213ca51bc2ad051928d638c871106ba1d32519c03100f21de43f187829463098413c4a2f8e621c42516c1f30d1d24c60b8893093fb180c32889fc9457182c353891a94531c744e24a2784be0aa41464a25866e1c0a511c05f09cd28861e7841c943f1ad43884a1d830a26e250dc3cf09cd286616a839e942f1c8c3804a1583361902509c6a50e05284619e870285130a2431a4a0f851a245c14547778eee00c2506c3ed09ed282e30986d2941301cc4f24a078e6a269a502c6cb0d11280e16980ba9403182c31749ff84be09e21bfc37f0bd127b629689ec93fb05c431049fb80be09f24fcc17104f127de04482cb017527d629489be93e7022405d49f186020b9a4f7c4c5138527b609a85e893d705c413e49c18a2227024f4c06913c9279e28789e5898a13d24f1c07309e927861e784de93bf131426f49dd898a1382096c12d0bd9276e0d3864893b3069c32249d78d4e18ba4eac5a30e01274e353863093a309bc36949cf8992132c47b49cd84ce1b4a483c25f051d1d4e3f587528eab1d541e5890692032404018444d8d0a11b422649cb8d4e26724e4c05b04f5254e02f8952938f0ae4130830104f11d9e3b38022938b0c5437848fb861a1bc23a8c75111f5270e1f684f2938313144dfc05f09c126f61b183a693770c5439586f08fcb0984359c05f04f50cc601886b30ef61f643f2432f877e11f41f0432b86620094197432986560ca24dcc2c9052d26de0a285910bf526d6388871506ce24aa4d9c48507b526c644c853310f926be24283e0935b0aec4d5c011014d24162c689049353100c1e149a786c61c521ffc3ff0c7d26962e283fd0a09268e352870093430614324499f87ca19224cec3430e05250618a89408f6700c41a987790fc61eca4cdc1850c6926661f6862e92e312344b847d78fd21f5a3bec7db0ebb00c43ae877c932f0c3417349958dc60a624c9c3e50b2e14124c8c0d905f9263e3578700931b1004281498b8c061b4a4c4c6030c5d261e3018632930b0d5c14c4983834219024c0c36d05ed25fe2d1870492fb17644bdc6bf0e2125e6200863e92ef1ac43814975847e00e24b9c7230b4e17b44b8c48f0e0125be2cb870092db14c4280496b8b7a14024b4c4010a09259e353863692cb099c14547878fd21e1a4b1c70509321c0a4b0c5c70e29257e01880c70eea1e263f5878892bb0e5417b495b83ea1a2a4acc4f3092e1c024abc5ad0e092556305863092a713142714951860e1bc24a7c5cf08c215924a6c32305ed252e0d0829a92931c8c2ce8704928f174c283494588c61592194c3290055250e2e88506928315ac378479f8fce1e7a49fc3f109e61264317493d87ca13ca49dc4010c891f163f387c49273182c36945ab899a16ac1f884f2926f0f94317493584c20c3413c49338c1a133c369493184be0a9413e492f879e1882496c4c70da524ae255891e92531b04493c4ab007124960f986909247066c333864492431c74381491f848600e248ec6050d09246e0c686309233078c17c491780ee01d4471491580be1fea489c3710bb61c62488c05104f9243e06c8560921b01cc146490b831a0a2a484c37105ed241e3a9800691eb001c0b988f4920b162c0154903894e1a3a480c77511ff008c3aa876891fb1d4402c88fb8e9e001a47cc4630d1d23de00388f580461d3c3f4876691e71dcc3f487cc91e31184477c5d50ab923b61a4870291d7100427f48e9879e21aa473c3f711cb11741e148e3831e0644470c00700621d4c3f5877491bf1dd401848dd80a2013a46dc3bf0d112366044850291af068432242c38586202246ac2a90572209a469c8c31156193445a48cf919e2346290850f10f5233e442850b1141) (q (ReplayFast.packedGroup 6 0x15602f82bb04c22c6c13e816900a90926124881c95f7168c4088337067a2bec406424984922e2e52c88c29677076c3454a598e0a0cf41a5834d16362e344b9495f8de61582124c59712be2964124870292bf14242908b8b119d092635285a30b2e0984124830b171a0b9417388c9100a22140ed80bf011215842b285070b160f04251868b08cd09262d385a904c22cec18082b507020b9c124854b166e257a59dc54b118606d615e8b3b03692e3615e8b2a94b3168c52c888297171404044880494b32e2c1508a590596200a52cc6ff067a169c2d4859714b2218a5c5c33715f2200a187c30f04060b925c4c34d0696237a258c4b107d210825c3c971092e1082579c26715e52e16445856f11f52e0e087810701492e0608985a111bd2dfe30186510c412df601e84d109e92b8e47f88df0b4e2ccc4b8857b15c617b25bdca3115ee05a447b4b7989a2010c27a4b778fce1a825bacb6111492dce130830d05ca1c0c33f81db0d4a2dc6345889c8d071a0c0f04b6f80c209fa5b6c53b16012dae00781a300712da62a186650dd925662da895896cf125c2794b658b6a263a5b1c6d70ff91e1e15e8261061a23ec58d8a31165609ec23c816900b2135c3b3876b0eae1b4c3c387790c22031c0f082ea96c315dc47d4b338b4e2cca1e4c7730792237a02ac5210ee6237c58e805516ae138202ac05d00aa0f263b383c90ea52d7e20086488eab2d74369862104da1d525aec6090c0e1d4a5adc33d15612d6658e8b0b16af1324265875296ab058c0fa4b53967e271a59dcaf7165605a459f8b3b069a0d2c37f897296a3061c00a81b895630c045584b4f898a22225a6c08913192d2e2d189e49693173c01c498d8a7226325a3c40900712cd61e784e292e7148459a813712e506d6130852104fa017c02c8af716561c0c38285a90b4e2d1c59c877311be1d7c3c787ab0ece1e2458e8137018e17bc17684b302b2005412781b4968f088c114822d036a0bb40db80c70cba1e2c3b18014968b02fc2b04b43879e196c26f86cd125d2d06111822d036d185617f86fa87631b4c27183b10c292ce62908b38967f148438285a70b521c0c595816904c22cfc0b7816902e209842ba8b1d162a1dbc46f86d30d5a1ac4114861507620b9413b84e2967f2cdc59f84c909be0ec43694b3f8eb21d5c3c68777018e08a41764b2382da2cac1308b37167e09dc5914b3f89c2139c58883d10ecd2cf63b988df0ece2c741e884e69677148459587010e0616a42d3834b16731dcc3bb88df0ece2c741e48b370ead2b86290826102e2196458c8ae094b3148457b8b2b04c21c0c52c834b0ee61ddc46f878f0ece2c741e48b370eae05a413e805f0fe604dc04485ef0a0212cc29c8854966f132c02c84e0879313241e484de95cb0a345488ae500f52c8e1738b2305c92cd63c787910ee62c74599c9710bcd2cc60f4868a965f0c04596c12f07052cae130830b1653018413d4b27802206ea592c17114612c8e114895e9643129451d496f8d4a25ba58fc60d0c1e238258ec5790aea23fa58dc2bd15ef098457b4b1984fa2c5e36684d90c412c560b4816f139d2c4e2b484c716152c4626484cb0ea12c3e36c8816961b022405b4b0b8a4626fa584c05f0fd9135626a8756960f0cf43824b0588ee23fa581c6a300461f822efc4a9156e177a20bc417082a179a580c0890a012bfe3088afd89a61b4a57dc2cb15f3022414c4af7861205bc13c40e189c2017c0704af58a1614344354af386920a32578c9e3106d2bbe32f863e95db0d341a5890095d7181436940c3818623da3dcc77f00f1001e1e980070f7d0ede1db848b09c2137c02c841508de1ee2574c2610da52b9e3ab878a8f730f4c3dc87c10ea2183c1fa4ae58f021dda571c1370eb61e4a570c2610da609f451886070c12018402c83090ea21d9c56fc57507a2137a070c4c70ad2179c2f489710eda1e4c09b80e10aa12b7646f879d089d2b6e26384f492e717a44b9857512012b6615c82bd10192b5e15e82a910111f8e18087e2912f225c56b888b0b5a21ea56bc59d0b4621e244bc8a51112166444b4ad5914215ac4494ad38bb22b462ed8038893f127c254844285670acc40482c70fdd0ace15982b10fd92b3e11e824102c92b360d28648959720e44278abb11952b260f9868a958f12943444ac5895212941e14097824a025a561c49f0985274e30589d29583048406d4abf91821a4c4584abd917a1a4c4554abb86921c1255cc4ad0d962ace01985e08fd7049404a451d8fd621ec28e87fa93f3023c14c494d84b2083c34547eb8a2a14b43fb47e9804e036a278c6d30c6613c4147417f82c205fa3f3c17112691f8e13082b513f11f7623183c282ff08440bf47d984ce0ce4155890a8f9314344f747b78e3e27523d2c35712991e8e1188ab280471edc01140078f6e001a3cac7b70f291e163db87848ecb1edc3b240318fb200c23b6c7e30ed91d6e3f1875a8eb31f8c3ac47578fce1d5a3ccc7e70f311e063f387808ec71f9c3b1479d8fd61f223bdc7eb0f491de63f487a28ee31fa43ce46158fba1852018c77b00611db63bc803080471dc4011476b8ed6008a3adc76d0045001e3ad80068eb31d6400347578eae001a52ac51914a9272e39289ca92cf182c4b34a7b85b629ea53ac2db14e92ade1658a4a936f1d044db4a798422) (ReplayFast.packedGroup 6 0x300e1a8806f05191ebe2ce87050aa20cdc05f82f6863b0c743ad87ae98030f3c5e24b9d8a822e725b0c71f16c12ffe3948b6097fb01dc27a4bb180be2ec25fdc35d17f30c8c17a4bf7846e0962597c33b165d0d361a68a8c97eb131c2704bf38a1e2772073c38501ce0e025f8c7330e2111c6237847113bd2fbe5f6838301d203944ee4bed81de03ac4ee4beb8a7214025f4c4c713e925ce0a385fb0bfa14fc4b94be7833a0d7c14e4be582e60c4413c4be3869e2a443814be183e21a2a5efc6d30c3b187427146198da6186426f4bdd8c0e18243a84bdb8d3e2f66303860911ed2f5e2bf88f693c7131428889e2961f1104587844497ab19942054bd380c22f461e883cb11ed28262858a08979f04742b04bcd823e0dda5e5c11b02992f260c6860d051e01d43ab451b87da146a5e3c3ef07e223825e2c4c50a222e525e1c3bd08212f0617b821305f9089608a85f883bf08940ac81de977f1b3c13c4bbd823605225ddc36d05e92ee62b0856501fe11fc01548f582da23d25dbc60904c61b4a5dac8ff17512ece369828d05161834035806f11c52ec6186827a975f176435f8718975b1cec4b04bab823a024a5d4c4950226237a5d3c28d04560a3a5cec14701792e5e2d8898e935b149c4d64b918b621c025bbc147059602f25a1c4c70aa12bde03e881c95db055c0ba424980d2279a03ec07d104609245cb8b9115ee150440182bb15d92bde2cb8aed056a0aec43088030e86051c5a185fa95db0c3447d857f0b022bdc3b787df16ee09845764b978e0a2e4619b8349067a20dc43082cd0e861b5c14b88ab0fce0aec4018147074e2c961d182330f0f085c12c424980fa2e44186826111860af45928b1b11f6092423c876f0fbe1a843c38aed85ca19fc381478791f611e415e8249069a0d2c57685b10f0d2e4603e830d11860af45928b1b11f61c14380824908f22bb43b786ab0fbe1a82586c14716192d0e2b388fa962f143c59d4b0d85962c324dbc2b70d6525ce24d84be8efb109c1de83dc8adb15b446f45b98efa16e2114c3c10946102a03ecb3f00f9087e309875680fb2074114821f172201f441148fd820a04ea30ac3cd083915b65ae86d280fb098446188c510e60af403e85970c2a220c36c88ab02e209f42b685350f03017c401456d857a05c432e82e1136e22442928b43125e15b4303860911f901f646182bd10e60df400f85e30e0a2aec380834d069620dc58b888313ee200c4e4852f12e61dcc3bb878f0f0204ec03e49f7828e14d44fb4b178e021a9443988c30a32131427983e507da2e7445a421f843e2e5c46249b7936e161c5d285610282036c026896a8eab1d7c00a421f9186231415e837d0826098458d86d9115605c432c827d00be2c5c02c87550ec21eb400a81b9837a06e410f824e8c2b0af42d688910b0e1b64455861516492e962c385bd0bf52e8e01187d096df09841858b6e91fb098457b8b2b04fa23f43b34b9190462e44114c22917352e861e68b9f8ada137a5ccc535160108a65cc82611186218419e830115ee271c13d82e705ca258c3818169021a00fc071822900621db446f87530f521e340f08aff018d2e7631f86d90cf52e6e583886097330af415a8862972f230c15e886106022c9436c88aa972b017c2714b938a6223aa5c8c7411189027e04f81ba971b04d41c24b8b8c1e061c3184b75877e11f41ee482380aa2dd44114ae18c221a82411c055119a1b5441148b18ec61daa411c0551046229446582bd17162b844584b8b80aa1b644664b87898e137a1f3c3e7099d01ee01e807a844308840dd405580aa227a5c2c4c5127901565b0805496e70aec35944cf899e13ca5a9c4cd0da5015602a8b3f8daa231259dc4c509e5280e044853b14052c5629b88ea961f12742604a878946119a052ca870ab9015602a80a516c22282052c055014a20545c2854b16e60d341a58786814b2d8402a407d802226b4052805300f92bee0c2899e950f04842b14137826e1db43c945ed8bda11c42f449738cba00445c3489383521922409c1a3052d0926130897280ab015444f41b58cc225e2070c3cd07e901560da82490e0a0d341a5833d00aa204c40f84c70ad21484070405597162c4c58788930af215d402a47ed861609ea124c59d112106d612481b5103a1fb42bc857500aa230a1d8c6a51675015602f852305761c141a5834d0e02098458d827d02e205a402a876f131e1aac58a83b092e70c2c54347ed8af2230c382833d06960d3458d8972836b159c13085970b52169c0da881f0ac202fc57d87ed057e017c13d8309163a2e2459f4afb8b4e16a457d8b3f8e060bb4173820104522c7446f4afb86922bec40441b5967e06d2565c47911fd06d62a588c30b4e06d252cc39315f106d658d8b1d171206d2124c2e104922d4c55d8acb10122c3c52c4b5384c216a42d385a316a6207c404852115ae0d244768b3715ca2594548805f1616237c13e815316ad2d4e59f854b11862c140dac2bd16a606d2582c349106d09261248b05103a2c3e382834b069a2c3c4614b2382d209f2587c52316660152582c54b04c216a42d38b3f1042207c15f852100be139c595827b04fa0c24582870316462c3a582c5a7160a2e224e4c2610616272259fc54b171a2cfc4614b8f96760b9259fc05f0576098459f827c971b0d2c2d385a91186))) (q (ReplayFast.packedGroup 6 0x1de43b3410d8aa6153c0868c049acb076c10d4d339a660a7a6b1c4c513993586046800e92ef048c027434b869625da6afc2db1539357603f800e9ab70b346acc125024e0a626abc19d137123ae29b88ea9aab049c320863f095225d266fc6a719bd354e28689c29aa31c14380854f045e124c1984d4f88c6102a327c6030c9d352623f846691d723ac24d4d438a1616642f34d41908e05c44054cad82460dda493c5650aba03dc06d449b8dae1b5427f85011a8a1b7c6a18d3d0936249c2518cdb078211146a48719024625d468a8039047608d465680830032003c0b28183005235042334cad89fe0f0425185011a8a1b8c36f86d70daa32b400d8bab001207442b0818108fe353601285949a931b5427f85011a8a350c49383c109461ce438d8b3f0e1a3524019811d0d8e1584343856705fa352e47d884c9a9300e435e823d08ce009c014847f066a158417a8d47809a036a6a2c7151a321c426a1cb3f11161c6c39c8d3e9a831c643458123047600e269fc9c510c1222e2bb856f111532b601c800f195a024a68ec08300ca02f2214c429085a121a656cd151025249e2808b3f0dae15942ae811d009a03dc06d8abd1a3a32b4493449b88f615942ae80f70906165223dc49b08f6130269ec32f0aca157407b84850b29316e0ce8296829f017c15b8c5a81f305340a780f9003202e269dc0fb066934e657488509a6f180c6274d3584761a2a699c18519c534c61b98d289a5f0d9c1b8886506022142696c5d91a571aec3884d298d7a1c4a693c2430d8d34961fe84fe8c9f0fb4327862e9a471f8c4104d2194821b4a68dc7371a36258268fc6bb157934763448abc9a3714cc2e385010e2213fc68cc1231255345e39b87109a2b0dd4689c3730071344600c81d89a1f090401c4d0d81221402571c6bd15791b1638f8ae2876f1b341db407d836201f2359c2bf0d651b0e36180370d89325e3678c9680fb1bf403e40558dfa01525d8c26117612d6e3938b5a8963144c2584ac7895a2b1a4ebc60b13ad27b639289ec9a171ad43244be785922f9a5aac23916a9336e2518cda975701345d54d098882127422243ff87fe00e24f5c04d13d5341e41d86d5107134161e286289a0718445bd4d0185fe27fa67fc59d0ad6179a029c05304f933f61b6829699f7002c06d4cf980be0a9c13d4cf78b4e263a67ac06919e714546284937926e10f2678c76716221b4a677c199052d33b6004806499d7156c17b4ce98e6a0dda673c36313712a8612f8aa0870f081c106838699cb11e423985ee968305c45a04ce38c0618c2670c18302c92d2e2858b4a99bf180c328891a99bb0d0c6474cdb8782103266cc0e90705335e382810f09e9335618b8cd38b021bc2668c57f079a137a667c2ad0521333630c83d2999732741c14cc98eba1f6c2dd4cc784163192662c3d30eae01042714cc380e216dc27a4c0f859229725b3c49916cd0b161628c0e99831ac44904cb3898e32ca65fc4630ab932f600b80a691af198c46b4cbb8f1e04e2497c657125d32e61038380838b0a7c0e282989747036417d40e581ca2e8c25a4cb78a32270a65ac0d90ac532ce2b789f49893143c6244b2384c62c8a024c0bd0176012404c4bc388862f0c2224a7f94fe1042658c68909560f0a657c52513c132b61b786bd0e3113562e980d50ac1134e26984d4995703c406e4ca984da1b4a653c59d0a42285c26f83d1079e2d0c3828b330bce042c11788f2994b067c3204ca386ce1c52650c735193f1b041b28712993b1c0c4b18c3f0446237a64dcc9910ca1c944664c998e3a1cac4334c97986a09a43ab4c9580461f843504c938c362efa648c25f1315323e12f82a3051532362ba8c7c991704cc2bc85e8899f0eb42674c89898a321e12f86d296b3017c09a8c750622029c5ac8761002d321607f80f705f1320e2d68700990303d406d41fb83f6086a4ffc2a913fd31fe2db83470e0d31f62d185e691eb0f441e588f498f713dc24a84f498f31314271817118ea0f2c13e828104ca2fb43ab820d0ed531de164835714b931d60b6826304f931ce02f865a98e3024414c4c6f8d722f82636c6b50e2527ae08e80948cb7196c4f54311862205cc1404a3987da133451c4c6b8ba61402634c0710b5e2792633c091053d319602f828095ef1bf457b4c6198c206b2631c05f143531861208a5e98bb133462e49eb82e227ac367892e98bf1a9c3814c5d8b5a13d262dc135014131663af801298af15dc5264c5586da1c4a629c34712013146266859909e9313e26286d2989b15dc3784c4b811214d42814c49898a13da623c55d188b12b43444c438d76175438c4c418502098c0d88174987f041c0848704987b0b2c04489849877022429a896a98730db438c4c378596051c1cf4c3584d6132c3694c338ade1bc2618c4c70ade1382617c36f05e930b61888279040b08141c04c2b8c1e1b4a323c19f0c8d011e02c804698530c4c0998382984f1b643a64a298aee28a2612c1f105f922c64588012984712543174c218aee292260fc24306f530760f8836f05f9306e3908c198ade271260bc3150e420e0260ac25f05460d0403b828c98270c4c59443e98b6a0fa42794c118e0a258c2dc4c0f862a1aca50dc527143524c602f8930981b06ac3244c0b8ace1bc2604c6ab0ee5301e1a8828d02221c12602c03f0189) (q (ReplayFast.packedGroup 6 0xcbc04c80370066090c11f82350ac615743f48435086e38341ed8cfb06be0e2c2f086d51c8d0e2e3a086fb07161802723c6490cea391c37d8d9d0712073a723c38f0726391a67dc033065e158c706832d0e3615741ed8597066e390a1edc03306ca1c3c196c6fb065a03d467d83e081e70f6c461404b809603ca723c503009a2eac07980bc9c5f389c4624e2d8a4a21c2691cd2310c91fa61ef83e300161fa2708c43309020f8a670c427077a0f7a1edc71d118d0266708800d1c5a02643138bbd19c200e406b81270abe28ec22d81f307b61a2c33086ca99c308fc64cc1ed02c92ef61b7824b86e200e204cce2d1c2200341e283e1065e0f7c0138029090210d421b84270aba049c125803912ea07b456680990ce2338204cc12700720da41b7835903da25d42cb8a2d00120cdc3258c9900ca05940b381830396391c2f0809901722ef438d88c7147a188471787069c8f16f42b1874b05de1bea722c2ef0ac532662cb83371932390e38288c69c5b188c7164e359c321c1269ac2431a6938b600683e1065e009c7168e33824e047c2af4e2d801238ca429c823109903ce07980da8cdb192c33688c51c4e208c420885310862124716884a9937326c4658e351199390613089969c23188c7084e3f9136212442e8ab10ffd38f64268861113e2ac44014e3b898a220a6ddc3631b7538e626288429c6f10d421384fe9c6b1ca44524e119c2200d41978009001a0f840138e3381b6158a718c32f0ac52afe2cb85bf157e326c3824e2d87da275a64dcc9b1c5a232264dc71d0e46228a64ccc99193538be45486a7114d38764668e1d114922de45b88b8957f2afc4664e2d8e3e228245bc89b116e21fc1bfc72306fe364a715c8cd110e168c4514e19918e220c2d1889e9c23386436b8e109c53231c45a89d31179388e45a83ed10e5384670c8e11001a192c1f0832f07be00a433286711c4528f651e88a90c16229a711ca2d0ac60bcc0c18e229c4f231c38f889e9c4b229428588889c4705940c286d5157a233445f89d3117138864638e1f8e42218270cc6231c3138762bb84de9c3728b436184ae9c33384400683c507c20cbc1ef8027086a10dc51680090aba158c2e785bf05de233c70686fb00ca1d2c1c9838f017a385e40189531105385630286209c2300342ea8e109c27384c28585110ff5384e43d85230fed38462ae84531c15383e6c288c49c1b2af44624e0b8c460f825d9c32700552c7e5d986d3069e2c7a704c123023a0bf2703c11d009a0262702c8b90ade2232701c02700520cca700c64d19c537fe0c586a90c6137f62e485c5007137ee12a835f074d326664c88630e42232a6fcc9df09be131c43c4df783d21a3a6fac4cd0b3214542794ddf8d6a1c626eac19b1ba9370e31f86490cc606aa046c08d0a0d22c60438038826704cc09a88b08187198c32040c18182030a6dcc3750b9a1c62568cdb90bb2370c387870b15a206a414f8ddf09fa2b326e1cdb90bb2176c6e18df19a261c4a6e1cdb90bb21b045684db99b8636e46f84dc39b9a370c1b98375168d370e6e687190c7a35da6dccdb90e32378452b8de30a0d36e61b983750e1a370c5a3800f1b7237ce14a86489be325f468a87149bdf0224165829c9bdb0dd401c4deb833a0a726f2c2cf1bc937a62e58bf09b7300e42018db881170dd4045829e9bcf068449d4de586ea021414e4de3880e003a6f0c0911b79377e6338d771b7a374c0074ddd8a5214943fa4c6786ea319a6edc4091bb30da41b580389baf343c3224dd58cc619126e9c4070c913746164894a9b9f0d5c17b424b895a049c48f41bd840a092c0de4dcd811e141a6e5c6b90d6e00e26e4c7990ed5371e2ed80910c7a141a6e2c46303e9370e0d380390d7e2aa26e0c74d0e292d164a882e704b7159c5a2421583ae075410a825a9b7f0b1c00880a29b7b1afc36080389b771d343884db995a6141a6bcc5c31af136de16a8147016d302611982588c2b1ab4604447188e2185264ec2cb13090156391805486ff14542d185770de20dfc4bf4c1784ba086a565c5610aba034422d802a81d30c543908c17070627141038c9d01d22b2a54bc325152d2ef63008bbd0bed350e2b48d4283df07bc01c4db58c921904330840a9b671b043894db18c162ba26d7c321063e00aa6d6c66107fd36ae1938325005536a61ab82969b4f1c0c4b183309973083465c420584120812456cda7115e1b544564da78db21b5c4644da58992132c4714da385ea0bdc0f58da181a200aa6cfc173041a09e24f9c2cf13e5283628c8a0c9b3b08640c04d9b8baa175c01c4d998e26343c14f4d97918e0d0c430409789fa025a6cac5fb0bfe120c25f4d938e46168c6c8c4c50a2a15dc3db857d0bd227d45998705187e08bc09b4d8f954a00e26c6c4ff0a0e14e40494d198536191468c86409b17129c6c4c565128615746c3c0f71a8d36164618729113d360e39588609533049c54c4d81848206aa0fac68f0d1208f40fa4d7f867235f61568a0e9af708ec0fa4c9b99362322232c4a30782119222fc00d08be07da6bcc45b005616240658560927719a449d4d77811e0a7a0bcc179159d35d63608718994f15a42638ca69a8f04746a34d73824e35a2510c5250cae28826b8c6610c8135be06882fa9adb07ac3454d6b8b8a34926b4c11f0ac1359e0a385fe980b) (ReplayFast.packedGroup 6 0x157c08a85fc988f11846234ec784a6086a485c2670562242a0f7c1ef147531162308c449d8b00d475885d30ac139a673385c31d621582733c4610b7e157251dc68b1a1e39a24a9c5610ac6175451d451190f6254c3fd42279cce2214288880483c30bac173822703c1256e4218ab911f5033e01c80cf12b53b0e18a883e8eeb03d43ba4eb983860e7a754c1a3053d3a5e067800e957315dc43d480987420e9416a8a688e5b21841c5c339106d0cb627180ed09bd079601c8acd001d01564d78055006a029451d845b1c15015602a89af065e3a5c2ae405583ca26bc04c838b00aa17042df85bd1476158c196870f8e5a19d2196c0bf0b2e1bbc1e2864b07c20f7c7088039004e10d43348d471d223b0438d86fb0c020cb417f81470e1e213c683880911951c3e56b870f118d01564d7838b0b2e026402a8675065e158c55c8e491d4b231c5bacb490e012ae62ea85d10e5b3a8c1eeca41147a0e76627888280ab0e741ef8669118e0154426439d83ca26bc1c585d50ba228ec2b1804b078a0f841ef8039004e10d421b8ca11a8e053405a88cf1c2d08962bb889a83cb1cb44d781e50b860f742b08435086608920f2ce0d0e5a2ae404c81e50b2e16fc1ce8675007203cc75c82391d8226e476147478d1208f4347439d9d4a38321cdc68b047219220f2ce0d0e5a2ae407989af01320f1432583dd16ea15742b0843508661d1c230845b0bf203c41cd8397073a00ac6a3803905320794345821b0d4a1ae40b38ea89d5f0aa415f87ee9d53231c754884711da20c255cc9af0b8223c41ee855d0ac210d4219845b0bf20454078803912b73abc015472d9c1a02647528d3d0e5a2ae401a8033024a046c3658ec512b6383c3a285970d16084c10783a51d85256e019895a9d8b165c7078b310d162d5414f8ec09d87231c75dc861160e213255cce0d1d4a34f43968ebb15722a9c2f04eb99d721a2a75dce0d1d4a19cc21384351c1e34f439685030b2e3aec0478ec1918e3afe41b8ebd9576213275dce0d1c1e34f439685cf0b2e003c74c8eb98d4a3ade38088c69d2f26bc1f0832f004e00a474b472d9a7a383475286730866109c39685d7065e1a2475ac6bd007135066a088369d6705dc0b24eb180661b2c72c4eaf8d7a3ab60f2868a9d5703540074ea98c423a9e30188b49d4b2a944d783e1065e00a434780a503de07d2751c0391d43067414b829f059e0e2274fc6c1033e192274ec4a714753a6e18682ea92170d244854e9983de1a2a74bc563158200240fa4e598196035472c802a9d2b047406a829f02c6003a025c55d0096158a72ccb31001d2dae5b5829690130d2472c470f8e1e28c452d883102e22022025c12100953a4e1f784f29d2306a414f4e879142148c4024e7390a20d2441d4b75886a10cc2fb470f908e1c3c42543dd96ea0f74242855c9c970ce442d40998c4602625a4c8b50d4e22f204cce4b1d0e2d2404c8e558daa3832729c5bf095d02663118e4b1d0e02645a4c3bf0d1e34d446d82f30aca049c7294099813212141f184351c223a1c1de83bf1c96159c1e28e551c1a161c7398e910d862d2472e8e9306b200e42e784ae9d272414192837b047613fc2ab82fa96930da45a48e5c9d233a2472e4e739cba39cc27f4e8f83d61a3a72ac1271ca93a366378e0c9d172eac2824b4986d62d2427f4aa38ba23a2449587108e531ca445188c90e5e2192396c5d50d762a8a394c72910c61cb445047298e521cac42c4e898ba213fa743c0991d0b188c4d74e839a6a07ac740c68b0d1e11843654e4b8c46392a727ce631c9e2222731c4c51cc539fe2aa8689095a1b2a73ec8fb109d39ee158890a9caf002c2318e569cf3231c44f872710c139de39288609ceb16240154e73824e173c4ba803904861922738ce21118939be13086b29cdb090c3884e6b919e208c71c84de9cd305940074e678a52143c3fb4d678e76359a732c8c51b07360c4614e638a1e137a72cc88510722a844024e53895a00e2725ce4b013239642aa8e53024e2b1e56380389cc3214441d886511721f644104e5f8c9228f272ac035023e28ec2b24e4b81320f1419789af0016395470685650daa397c2cb85871c95397e2c385670ba21b5472ec8cf1cb7277c4414e59813226bc197800b1caf159472ac0f7023e036a719c6650d9502663118099065e38cc7298c470071394e12186888133188c04c4e31921e38c42ae44a58072129465a4e518a0e13fc29d8baa81e703cc4624e4f95ee210a27dc8831c4613ea4f8c26113e1393657b884c858b09841624e45806e0dda718c3bf001d3506154827a981b20ec4438aa1100d1c3e6a08e148713013404a42ef90c21cb444f4099865e02647068c0d0dbe02641978e0d0aba30341778e33078a1c3c1ab83890e820e4c2b186430072173c70388cf1c2e02dc21a85448e1f1574606870f1c661d2c2df8038981b391437d4abf8cce30321edc51f10f50e2e197855c85df0264197833706de158c2ae82ef0b2e383437d871b1c850de646a88390546218a04cc32f1c66384404c8abf07b60de471887e9086a0e2c2ae85970daa392e19b8e431c93231c4618cfb8e46227a02ac8c300aa227a1c4c38f07121bea1edc32f1c660f6a55fc32f1c660cdc67d8e310fd200e42ae85bf157e19c4723ce2f10a533ee19783db91de00e204cce1119c2)))) (q (q (ReplayFast.packedGroup 6 0x2b044a988c29797052c242862307c207d469e8589065e1594005866d01b600d46068e0c8cdb052c242862303ea34f42c4802b065e19b2559c31510c5246648c81ac90ff204443f8881105606344aa49539dba254476d466b92c217cc744447d8c0626621dec65f0cca0f8a0fac1f5029615541de85d10b9e11f43358665181a395223ec14b090a188c1f142f99b5e0be21dec1f50daa11f42eb85d50296155431183bd007119b67478e0c88fb07d436a81f50296121404c862308fa2acc1f083e30b2a003433280251cfe07dc642866c88fb188c0a585550fd20ef63a38e0c83eb052c67585871796174472481f51796174404c814b0aae33ac482847d114a236c1de89530b2e231c75f87010d4a224a5e5c14b19d6161c4678567078a396a48cc2391c2d236e192891887ab382c46141f588fa00340a58555090a02641e288db11f231143a386a50fd2229401c85d702362f2c0fa8213041e303431183e30cd2326c38d83a507a9326e2b383c51cd52f2e46785d70b2e07ac4828c9b0e023872560ced5119111f6742814b82961b5423e44fb9c7613ea336c66d1c1922962e785d3007119b632f83d70cd91fa62df870f8b8600e2385c577105d10de17a82310741109e43685270ff9052e0a583bf009615720dfc2c91d7226e2025c14b077a0efc0058099078a06fc23e8563014a23340258ac1190203c437d86230fd210d421b88a50baa17442e0870b00721c3c32481a9084d268e42688cb86022182452c0a50ac61fa438d88a512a619a442948a58e36165c2df85bd118e22943348e4c914b19d47518ec088fb052c1df88cd08f9071e7258846837f052c1df80990ac602940688ceb0c46071c38d86fb0646219c2ea871300721b040df48679186151673b88c687ab0f5446588630e4e22821eac3d50e4a1c8c42c43d5914a1cbc43341c782960efc2b180d119d6002c0328623014a0ef404c83c5038e17542e885c1007206fc3608ca11d3e19245e5867b035210d421b8426837f19cc33a83d500560c9412886fb0e1606fa0e3c14b077e158c6758623119a02941de800d01320f14716802907aa19cc71883231c8603445e585970cf619cc0058065038e173c4d141c78cf619cc2f088cf0a8a3bcc0d081c71c0d390e0a583bd077e38b431183d50ce6165c33d80a50b7e268e01c819f118e268c3244e3185ea07dc11c823d0c9138b60a583bf0ac603446758623119a02942cb83bd0756003404c83c500560f8c0fe832508261bec17a81e30072122425685cf0b7e233c72d874b118e230c5ba862b0cd219240d5888313ce131403484f3193a0fd42888b1d0f85385e119821a90131d144044da1863e3682705cee11cc6220a6d0c1e31d8d27be292886a90e321c445988811c5a27ba0dfc1e3037e086a675c6230db5338610782f49413078c17a48cd814a311c3a38038829b227c44188371412200a0a5c14b029a1b5423ec6231c19052e02a847d0296243c2ae85611596035c10c846103de003a0a5c09900aa2fec0a58da088fb015404c8ce0829b053402a80991c1633ac466847d086533ae04c8055029a33867058bfb1b42026402a8ceb1c152fee516855b1dc510ce466855b1dc60bf40f581f1005603ec007843309492c866758c0c919b158c178868e88670494027414d829a0154590862319c2026433a86730d8610cc5fd871b01e61bec1928323119a39e41978ec90b7e158c01c82f1032e09140e4816497f73384311814d00aa2c8404c8e3112a7165c7524427919e381a0a6c05512a6034406b8b210012188c6708099078a19d43398435086e109c7448e310baa170401c81ed1c1a2fec0a68065119e3a8c703ce07016a385a718ce4311992c8602a8e311642368665a800e919b15742b0847d1b4123063258ef1030a38a245dc0f306f222ec5a487031dd2255441a834310bd22ee45d88c1119a3bbc4aa4ce180aa02646708aa518de3bdc0f98efb80723be606b82fc9def188c02a8ef7001d382e2ae847d1c153bde1978cb49de712a425686489c87079c17a83251c193386311805501320f841ef832f19c200a43348cb5014a15740c18ef3001e3bd42cb85bf095a383432489db14ee0c8c73c8eeb1c853bd664c81a500713bce2ea800f193218ec0f24ef183ce05920dfc1bf04892a5638d8a951c1d3bbe46386ff1ddb03a44304eeb9b2e20da774c85d068620ca773c1e700553b9645e895511693b8e0f982fc8f6f22743db88809db300e40d18c99993200e2701ca2d001d303634487470d95052e311832e80ab015436a814a956700dc55949af83520a5a0a5c0550c460f7c332832f135e052c40c8e0c940b39cc60648198e8e311c502414b82961b5402a4817914e20643f1885c8fb3205c42d87d910612fde42e83391065052e04c80551dbe0f1431183e107be33840138029086a19c47448ed90e721c543898e030bae2fdc1d083a505b2052a76ccedf1dc6227c57a8ed9149a221a771cedf1dc1348e69188ae95eb0bbc46243db95ea0f6c4344ab99572221a770c8c50aee227a112c22511713b7e39b8a9480ab188c02a4edd9cc6210a76dce6310ad3b66378830d108a292441f4ec3861a3b0a76bc08500713b5673188869da721344a888609da316f42ae4ecf80e62bca766c0f31c993b2e026800e9c3b2d3c70e455f824a04742af4ec98b86) (q (ReplayFast.packedGroup 6 0x37125d9c17703d2086a5c0c2d5028e0ea2590c84912a22172420c84112a22152582c45b145925de45b8977007117ae2f388ff09161f3c2f54a7d81b222dc4a782fd0ba607c401c4a25832e1b6a353ca2d14da116c6d744b581d20d14353412d804623fc3e888df096a04b22f5c8df096a04bc2f5424588c609124e5cdaf1b450396290856709be179c23789cb01c928366cf8b0293971abc245862e81cb159c48284e10bd2179c0fe80e48f9b17a42f38c3f0ee61f3423984b49373368c54b8bb293532a5c48248ef896a17ba3dbc02b028a1eda18bc31719b21bc2460c905159522fe22d848690130c6c66946a799aa314a277c58117da1bc21dac6a71c02275c62f89cb092a0d1408980310eee1e843e28193076a056c36943b5892a13bc1da83f282930c8c37d40f181e205223dac70106a7275c24a89d30d2e1a5462f811304562ed401888df165601843da8c7506a62d5c643451986ae0bd227dc08f07f2003a0cbc6d9032d10be2e18560832f065c46340818102003a0dfc60d0c5d065e0cb80f3037e19bc726442198c210840d18e8083df141c2178500837f06fc0cb83e10a32213431287bb0cf203cc4048337038a01a40f788bf0dfe13ea45fc8c510120cdc380859711f6159c2ae8c470ac2116c7588ea283df023c048800f03de11846228926901309844044519837e065c079851914822c14404c8c5061a0ec228cc19710990a2628c83ed051229820dfc19701e63b34404884d16921c042cb870314220cdc0e288c510c223ec2b385611a8e013408e8c8101e206fa404c84d169223b441b441f8eba1f4420f43b185ca0ec4381442182c63182110c30d1cdd062e0c58220883f107c210846f096d189e6d78dce8aab3bac38244a596921c0a219c4a5121d0fae31388ee832f1b640cb83eb188a10cc22bcd35024e00e2219cc45181a118c2aa845b08662c821f5c05501e6065c22b87bb1012380c1f5845b08c207cc0bd868b159600ac3658d351909202606c88b7121e15947418d3508b611840158a0d00710fae02a83ea88af115c46247bb88c60f0c34484ab1819115e257845707d512be51681f302ca118434582410d95115e06c88b7121e159469a856708c200e44e2835b10c10fae1f584611962003a1f5cc0d0713118c0074197832e231a122c3f90785065e5a480f30f7628940cb41e78ac2157406884570055065e312824503ce2d2436180f30c96206c06880d700560e241f582f502ca0bfc0c281970072114c2ae8567090612bc1f286f10c6a22e21f5c0d1005611ac06b8b490d8603cc32581ed02c600e424484530aba159c2418ea5095e0f94381811307d622e44eb88be87d72d2407987031a7e1bc44dc831b063220dc1a789008713034401588b701e60e2417a82ff118a003c22b83ea8713034401580f303ee0bc4007823108ae15742b3877d101234fc462424583ce19bc02a817d11822f0406c80d707120bfc178831f042e091400788c5169203cc45d819d007211741f5cc0b0ab909165a486c301e6091445d81c5052e00e400782cf08ba26a404a43899782035c06c80f30c960bd40f1820f118a0fac0e28039001e11742ae83c30ace0ef407b8389186e34fa1f5c0d9169203cc3808b490e06044c43988b5117a003c41b860b13a6275c1d58c3507d6238a45dceeb0e0522de06c890f17820bdc2b2877d01fe11fc2ca41e783ce1eee2cb80f316e9079e3dd81e710ff035c40dcbc117011eee5a480f31449079e31281e68f6f1df456041e78c2e079c4614397863e29dc77841e78cf22d2407980550c9628940f38b8101a200ac3dd81510f6e00e464c8ed90e0208740c28a77118a2b5c45d82ff0de231343818567113e044c25e83970a6221fc2da88b513a618c440d88350d9e2f243bb43978bee0e5c2fc47b7969212e422984871c361df41f283fd116e275c3db88be8f772d245128b810f7629f25c0cbb905ed1eee10e841316920364068800f00560eac23584570aba0f0c3be83e507f20f5445b83d30f76275c5ba8703113a2e044404a7d94fa07dc4c841e78c9603cc5a48a250cf21b0c02a81e703c60bd410b8245030a192c7724ac18bfa10e42fd41e781e62d245128bc101b229f40f38165030a3b9253ec03911cf239c0074a0d824603f402749ef898a28324d9c77d1595254e69a8a7c8efb161473a466d99b6141a127c7730f56093a313c45d001d188e22e8038877b00a46a641fb8a4227ba0fac863149222820a5c219066903de2b280d903ce078c0078403077d026632f8e0c80ab0f8402a814b090a0ef202ac1f5029612142b383c50c46161c07b805503ea02641f087150c461cd40a586f7120a377c38c8e9d0d7e35d431386610cc626cc12e800d077e07ea311c09907c207d402a8ddf0e323a7435f86390e2a35d40a58567077e36241e2871b11860f54560873b12a50efe01c80d70ac901560a580550b0e07d42428567078a188c07bc77d07c610d45e5405587c207d40a586230cda0154242877d077e159407b8d470016036c4a38567078a0f8c33480f31c9e230a1f0c3e10daa188c0a5848503ea0f842c383e3086a1df42b383c5179713fc72e43e18c4607d404c83e117963b7c69e43e18c46052c24283e100160f8c21a8e11065e1df40fa856701320f1469e85650b122f2c335866d01b604542ff871b0e76) (ReplayFast.packedGroup 6 0x3c03f8227076a2c843788a61061a210a598c3671da523763d1896111ba336c2b2855d023a17cc4b548dd8a0e19ac5e741e9817228dc69c87110e321a2439d8d3508b6118c6bf8851007207a41308e591af2048c6978379166209ec46e800e9aff02e438c80390f4639646bc81230ac22cc42b3800f11f6013c421805117e535e63be8d790ab935a62558d8a97730ef45dc4d3995722312278c4f11169344e1fe8e8895733b846a544f1910622f441b84f1103928766dd8718828702e40a18a1d117222bc301871103961c345538ab896b7090c5c741cb83961c52553c715048637b251bc6bb154d287605c81430e2a1c44121870d00720d9c08f8c0d0ac11c3635d8e0c8397090c3d1892b1b1600e20a1c143117222bc30180b9143a1cec432885116b619cc0e58887098a22e43018d388abf099c6bf41e99b72344a0e5c8b90c9614c4744850107ca01a431786a50e320cdc3d1803906e620ec1338a36828722d470680b9143a2d6c339867502861c343528d891ad222ac35e86a50c96180c67183e10c5e06141f287dd00720a5c0e2808b0396003c0b2868703d21df42af4d898c9614c474483e51adf26244554d699156358e3018d4c828702e450e873b16b61c640a187191156180c6b1803906e635326b1c60306ea35364e6884c828719cc05c85310f4607bc744803908560dcc0a18c0d8ace3b4a0a1c5610bf2351c0a18baa943b3834462867316b602e460686bd0e1a1a943a68675116a33ec01c884d1a9a192c50e4d4d8ac204740f74a1d9156180c6718a1d139933ee2b38d4a981b2d6c60649cd9c76273441b4c0d8172303438c4ceb8d8e1c625d9c00f065605de0bb816503862eca665c11f0e3133262b28df71d55311e12b839e981b1d345d2c365171f0d9c01c4b5b94fe383255cc851110e358c41d4a7f88c202e435d8688944b0dc445b800e844b089459049b98ac217f449bc115007113c630584f0919b044466448bf860e2e3a278c2b1031a099c27848418d4a246a3f2c6a50e2d1ed61b987128f471744091811f0aca07bc33647659592003a06dce9701b5151623188cc8a3b174438844b9910e2ae442b8951108510d62eb8d68876b210443b40b98172231a0cbc05911e902e60cb86750ce6289405c88c30e36151467d87a31006161c15f86fb05fe0c8c3f2884c8173065c45580b9118509463688c12848b131457441c98eca1efa072c2ad0682283a05cc0e5032e28f405c8673082619d432588b5169206c41da837d100622f415f87b481cb22d402a81970ce60724072864b032e19cc51280b900aa0724122860306521bec3a08435188e0ca46d1835b04a1091612280e588b6039445f4245848a332c6e287bb1cd2311c58244359006227c42682bf0a52017c13086d3163209ec26484cb02da05cc185875711ea1dac2ba84e684a30ca458242458e9633ac37d41c98c0602e451281970cea192c2b3858b120a161c122851d03920ca412b82508393180c2c3858b0ace353440189c10392215c5ad884284a32cdc21a4245944a162c1288329032e19d44828257176619cc02a82450b0e159c30180b90c96003c01d8434887307ac5d144359006227c15f852d00be27d43688b1909ce059c47a821b139207ac4264251944a192c6a68250817302e446143538472058c0d740b9817222d20e4c87b1c6a131419b8ae91372211205cc1970cea19cc51281c90f4602e41a985391c322dd21a9c1970cea19cc51281c9017222f43d1837d0c96180c53785971c320d4c58081cf855220da05cc0b90652162c22d8055090e039625c8c0c81731e8c05c80e50a72386438040e581721e8c16a80190c06192c02a80e5103211ec49b40e58c06162c482825719c618bc0c283e5039e10f453c847b0982128434640b98f46227c30184130c9602e421c84350a72386471d80e515d2213445f8c471b46254c479c35b007102e635886af0d4a1e8c44f860305aa006405c864b00aa1eec40c868b188e11ec22d8a79087a0f9453f86331d8a06140e78255007102e62098567120a2cc42908055017201a45a58883048a17be041800e817302e405d80510256139c2f485ef07a216a447947a385aa00642c38741028e14fc5608ba50b7e170c0248dfb0071072646181c9032e28f433984130cea06c432583b48393230c0e487a3144a192c675c81904a2116c6d54ccb90c233ac6d58d8883931e8c51281c90e961bea128c86119960c0442641c98f46065c33a886107c2072412880270f76311c1d88e69109a2c164a9803884a3218440c83b108b6213401581eb04a2086a0e4c16714f207244e3884d174623e40078d6f17662c140154ccb916a2184426860305720cf41308b190da605b45ab8ccb17951e8e5128d4d1b8909463d182510d161a3c25386ca9b8b21846c4c3b110993536482858b1d0626e21d8c33d060209841d84ceb897a22fa1dacb49116a218445e83b50e013366139862099a71a9c00747d580461f542c14cb194f2073a64dc21912a5321e29884fe990b161425e85f6853b0b241ab829c93a31d9c477cb1113a21d423e7c76711fe1dcc3e7812f11dd32066b780d118c308ec17b4c539a6a0e9a622cdaf06b20e9258ccb190da530de69a8c5a98170b245f6ccef13f2003a5e5c30105720e02247c497091e28825e4c4e709be01844e74bb9801a))) (q (q (ReplayFast.packedGroup 6 0x3c01c8b6b034608d411d8b2103ae3acc216877d0bf203c42b04aa7918e218441b872d08552a5612287d90a66140403f86ed1a36265c7388b2114f62eac67d856093a31d0c2a082d90dd90916455884d048a22d24cbc2d11641146e28d87fc85770aec63947d9967e213423e87d90e721c5419b87111c8202fc2b284a716b51f6654a8b3e8cdb14dc01c811f024619b42b2447d913e11f446247b791da20ea3d1ce2f11f511f62bb8e2f1a9510ae15180e8844b089445c41ef95621ff203fc07f0daa07ba109c05917b107be45a807f0dae01fc109842b08fa1e8c33881ef0a6e13fc6a287391cc21edc3ec47a38f4601fa23ec42b042611f403f86711482358c43e84c5127222a44cb87d888fb2314455821300fe192c4e8847d152a1a9468b49d1842601fc325873913a21c42215c21300fe298421587370e221c345534b318fc621824e8c6a508fb220c23e8872926b348c42847b7909a20744308171056a24d2215ca951189084e03f82130ce210ac1da87b6848b0914441442b80fe084c33889d10dca050a109c07f0cee2c84723853d0e86084c3db8ab5085617fc0a383a88f6f2cc4426421380fe19dc723853d16420b341098c871a4a25ac1fc808f012200e41af8b6a8427084c42888af048a221a109c07f16420b34723884d061a098470687430cee14f464287b7103a2dcc40181470bfe12ec1094bb38ac2157466d8e50966338ec49b88aa964339c44a6ce4d118d0ea640e88ab106e24c440142138e86084c1298c5284271d0c33b8e33129a00e4345814104260ea248fc259074d1f663ec88468f47050c375871511ba1c443d18d2d123d265e39c8715132e1c42560c6bb00712a5657a8a7f9dc23b4a530c739134d274644188731c321f2240bc817109124de3018ae882bf057c00748f1898a20420a1c1430a010ed6299896b028713fc66d87f080ff02e403f871b076a23c44d18143126d268e46189b910c2036c19589978d7a1aec5c748f180fe399405c88f1174a2a52478ca7f076b23c41da88f100fe02e44cb866f11861c6c46e81f9109a26e44d1886093731cbc44f49a3940e28f44e6499791e224de36c867291bb1c4446e871491e301fc38d80b91c1e3994478825d117a213445a860b139923c64cb871091bb35a4693407f80fe230a3f8c55d1b0e1592157c073055e0a3a10dc17d043513662bb8e7c86571cd438a41cb997e3aac2b0419780c2065a067c075051901fe05c807f019e07e436c81ca829f211441f814f0fe107e65f885870e6623720e5c0cf00fe02e40fc832b0e6a072c26c48dd8aba129c693871489b3281c1ee432b819e07e41f0867311ba13642b0855d017e129c19548dd819e07e41f086750ce602e426c85610aba129c69386c71d4215742b081ef011201a46a3802708ce0fe44198e8889b307e4067807f0172159c46e88cf1cb6213451e826115d2218415c830109b209ea46ec6f3039520ce28486f9913e21840a7880283f319cc067807f01721c4438c87350de635cc2b0855d017e07e4312832b8df2268c19546f983de351c02680271b1a0fe423341f9817201fc38886f30aba158438c8d730e6a033c51e867309e2188c0fc8295909a38ec57441f983de023c14a8d47001e00940fc816502ce21344e388608cf3217c156883486572134520832a8c4b00d472244f186e61c62067c07f019e0ed636c8674819f01fc36c80ce8287161c5608bf10d761af449b8560819f01fc05c80cf0d761af40a181778e6a2e3c38a41438172033c35e86bb00fe050c2b08cbf0aba116c34380391ae605dc37a871482ef032c06a802b02ee003a0a1c07f0172241437986f903961c5419b814310990cae19582e681b71cd438840cf80fe02e438887190de61a242b08cbf11e235cc22d80cf1d32036a195c24706560ce40e3885d1a6e215a195c833106234dc4154247908e212469b88428287050c42d885d10ae09163018244828709844e383011796059c17282471ac901fe4628d39028619e403f80b9109a0cac2788d4b0ace15742b084a7017e349c3638625076a204e45e88b51c7636c2278c64b109a1cec12e81cb09e118961868a410e5a0b9a1dac53103de30ec744808f05be0fe4409800e86570cac38c4143828623120eec1dd13a1050e69c80b9109a050c39d871506570cdc12d4143817234e403f81430cde189446e89b9109a0cac1da883704b60ce443043b587c20ed42538d270d8e3a8c11e82370ac2086c3be49b9909a35a469386c7175a08f411b832b04361df42ae8cdb1d1214d44ccc861058b0b1440149979ad2349c5d648dd8e320cdc426825b84c2352c12d899688e312ac25383c3001d0f8601a80330d8d097639d89a683d314d4049407f9a72050c05c807f146e18940f488c50d7a00e46bc81c304ba0cac10d8687076b33ec2ae41c38e76328a03fc1431a720f8405c864b036219bc51b81e90d4a1af403f88b910a221dc01c85251af223740fe840f110e1f741f68999199211c431a860f0c1a1a1c0c28eb3001e00ec3a8879716de1d9a03fc0b903d21af40a18a370cde34e41f080391af200a425f88dd081e1f74664868700fe15844dc80d50e762eca03fc1e90172050c3258d390cde28dc35e80391af20f8446e840f0fba332434386a50c4a159c59887150e7617d41958559043604a40e180691d66) (ReplayFast.packedGroup 6 0x94c640802a872f29e401583971b42003c1fb803893c7220c4f18802996b32d42a28e0286f734d4741837b0efa170c56543f789760fdc3118e529933170c23e417f993205fc6c4814a9b8b27ac17e4dbf941200aa622c033006e08f468782fd05ea074c068814a83cf243c0f681e303ce003a129c253188919de3a189d105b2051c2a08049039b19dc0e683a69b7739c42aa4d9d8b0a1df46d78e8319f31df421c8a6d081d334e4878cbf19a5326e12f8cf88433243c7338acb081e00e44a98219095d2fee2318cbf1d1e1df2207c00f08c632fc2c283e30d121f74238840e944b0b4c4f547cd987e0e0a336ce831c1911f61df80d7116e3b8c00743bf806600d41df442f81ae0dac5e0877d085d02363e6808d0ba211f4078449b86ba1c5223ec5d10daa126c51286e10a3a1c541b7836d125611f43364b218eca3832512c03512260dc451283e0945b00d46a2447d894e2c82046c6d5011a11f2353c1711631023636a86d71c1a1f34353808d0daa174c2e7803919360d645fd46a78dae1b543538e0c8f770d6c365c35900711a9e36a86d7011a1eec0f98a2d0d4e1a2c23083590d95352641d825f1076201c693c2a713f5326e01c835903e229f4630c8f9001d1eee3e68d3d011a1eec0078a7d01b20d6c1ac894f0071316e04482d31b7e2be261bcc6105f5208640388af10420aec43b4bb3812200e2590ce510ac9292628f85230fe9130627f850119b6057a240ca4910751106221844109021302582c84510b2349c3fd474994f61b543a4408d918e39e404680f10b2e155404686d516421b543e6808d01e2174c2e782d10dae00e461b8e0c914b15946a48560811b023440cc6d50ed31b5c7064721913621743ff86e98a461c821dac36918b5057e5d58564811b057c36b8b3f0dde1f3404685370ed2371400783b51b3a1da42808d25160a021c01c84af12a6060e10c8182811b057c36b8b3f0dde1f3464d8819011a003c3748d9d0f9a12bc4528183077a2eca452c1f3084228b4345829708c2090c365408d8f9a1b5c59f88190dde39e453e80d9129e10346ec88c7011a165c2aa408d8f9a03644a78bb3011a229264dcb3f0dde1f346e28c9b1b7537de27f8cdb0ab9371636b8819167d057e59f86ef0e921b5c3e6815f0a6e29ec53882d110321da40078b051b3b173c2e980391a6a2fea582c5011a4a3514049476994fa03644a7876901b2253c4878d45114b2abc582415f967e1b5c37787cd114a007440c8d9d1b8a1ba437281f3001212bc516868b02be1184365823703ad371664d87cc9b3b003c6dd8a7d01b2253c37486e51bb206bc53c8d9d1745206637788189b77003c53e80d9129e103427f87698ba61da2452cb3f0dde1b5c3e6853b1032229464dc1f3145a1a2c2308cdb0d96090c5fd84fe914b36ec00743b58f9a20641da81f3095e28b4345818308c2326c36543b5801e0ed4452836914f91bde37b8dab08b632d26dfc975053536ee04180d90a06253c20647cd8f9a220a6bcc83b13c6201a3e6c6d71caa35e436e8d370daa1f341ae8d8a8f9b35e436a889f118a38bc36e8d371b76231c45a85770f9a20da6ddc89f059a26140348b4b118d36e63b28c1d0071206623188190f761d1c73f8d3c9b171d946218a25007107265e081f6837f0fbc0df4017802e07241e94d8981a20bf26c3c5d71aff0dc438a41318af204c42f44d798daa35e260ec37114491d963b280d91839289606b8ee30066175c51283bf88c60efa3b2c6bd03e21d9423186909af323146b2c8611842227a6b1c6bd17c134ee54c8bc11a76013a4bfc7010d4a2b223e6c97f0b461f242858b65069e1f326afc19704f1351601980d70ac2159423f8aaf077a165417d80fd12ee3514233800d03ed351623181f3001d06be0ec81d5046606ba69bc295118534be1678dea852b0a5445a86031a531b5c4554a6785ae299a5e1c01b1785349e18089b69a47216c4db87fc9a2f0d946944af189ae09ea0bec25702fa2bc209fc53f027e17ea688c7670ed61d443cc805904f609fc15a817499ff01842bc84e0994f0184270472f8d5a1cba144c65305111c8e3918ca699f71cac66a4a238a4a288a664c52f1b7d011e132804692fb1ad4636897d0e22176c3b44b598d6a1cdc22bc7110b96115c38947699a6a00e2390c2b716b112d639084b48e5f1c7c3b44343868610aa19dc72f067525de06c89769957389c42945119c26144254ac50b152910de1ac843698e7047c74a449b9a36126a629c60b1bfd23ae68d88ea97e31c7c67f40478996011a3b2c6bd0ec9070e2e681c2979f098474d4b6d9cae32fa586c2c91bf528e629a8b0c8a27144c51c4b23857a2c8a5b5c1a9168d2d6e2e08bf0937326e4430445f806e117a596c11519552bc616a8d1095631d9c59c87510b4a3a4a19dc33b16592a9e030857917e52a56030857913b928362d28997825e17a2454c3bb09e6168422847d98c16193456f8d9f127e1d9c3b986a903222552312c6250db222a2312cadf141913ee5ff886481e31b54078442d9c2638ec44188031c322bc21dac5370a0213ec27f40f18dae03c21d4c5431abd08d61808261136d068e312871881e32cfc3ec807f048a14cc078874313a21bb416682d7075103c642682450fb20ed412287d9156a0fe41fe85330a0201fc54a8737154e2db44cb808f0122)) (q (ReplayFast.packedGroup 6 0x2640a585d707530dc443f435981ae094e1b8817e8433003401c840b0d822b320e8c039177a1b0410c414b8dae02640a585d5011a0744398803904670dbc6d941d18132052c2ea8b210071060e360800f07f618fa0a5c14b013202340f282330306197c12981d100710bce5178e0c84a7023432f814b0466023404c81e50072026404686bf001e10845178d3c8467023404c81e50012036448780390aca1afc2308453145e12720f2c36f1ae9060e36b81830072023404c81d18d7e28bc1ac4183813202340078183085e35d401c41838d7e101431f414b8132023439b85c11dbe25ec0a5417f8066072204cc2530132049c06b808d05e6046c019817f0cce2f0436f86e7123d05fe36b82530132174c0bf86d50b8600d42cb818303ca102c1e086890d4a07420f2c2530132170c2e9818307b6049c06b817f1dc6023436a8e2f024a165c31f86a503ca003c4c8804f0d0e014405285670e02277444441e588c60f0c0d280a48307094c04c85d305e6049c06b817f1dc61b542e18e2f024a165c0c1800f009e272c028845b014a1a242b386a50e02222471289dc83a338bc75b41a5890a0f8a0c1c17f08c6094c04c808d05e6049c05283fb078612144e5417f84a6026409380d70ba600cc179808d039200cc01a86c9001a07945ea82188133023404c8c6f1b1d026636a808d013202341298389085e00e41ad89910466073417981d1001a3bd40d282fd05ea1b5c2ab855b1b5e060c16b81d7085205fc1ef85bd0986121a0e8c08d04a60e24217803906b626440e6800f07520fec17a808d05e6274418f86d70302074455e882087ef0d6c4c84389895212b431f42f38daa0bca1bdc8831c7613ca179c25306f61b5c17980d7024e3b8c70642f3811a0bcc36b8e8d00710dee04682f304a60dec1fb8c6f0072035c1c4800f08c61a2402a86390fb90fde1bd809901190dee36b837a875317846f181cc86f70dec1798253011a38341d485e1039a10bc53e8de2875338341bd825301ae049c1c4800f08c6029455782f6871304940938d3a8393072417e437b811a0bcc12985c3085e1c3c3b486b903e21a444c88388846708dc119864086b708e411e864085e71b540468253095a12a457782f306b30dec70642f3811a094c25484ad0c7e2a942df8037006a0154210800f08660ef455781f717450aee4558803103a0aec43942538daa02341fb825283cb0034004803306b61b240f2425390320bcc04683a906b2199436a84af0dbe1b946ca811904a512be23e8252875302341ac866505e60ea425f82951366009436a8033077e326400789770232019c36f85410bfd0d6617986d5011a0d6464c835b05e61b544d98e7103d6326419b868b0d4a1c0c4634359885e0d6224ec3bd0b2a07dc07f8ba286f7118424e42f38daa0bcc1bd8768893b1adc4924481894e128c4ed437b954a0232179c37b0f761b5404684810cbe383417986d5011a3514129448186f61b54046842f06b6351223fc827105e20ec385848085e70dec3dd86d5011a127432f8e0d06f611fc06c82f318c111fe36a837b0aca158423f84630b2a34d407e8977001d127636a837b011a28b4217c1cd12ea24ac32043f78dae0fda210c40511c9074616b819f04aa0742207ce2b1af2221a1bdc37b0dae023436a83f7954a38321cbc037006a188c2ae437b8daa1b5c706808d06b311f414acc6f0071094e56486b90071086632081a502c63bea0f2c64903ca058c77c41cd8c8a343c31f417f8816248c00740f7894e128c31f40f18c8212ac322408d81ee1b5c36a808d0b821cdc38880f11dbe1c345de414b86de00e207bc08d01ee0a542de80f081ef1b5c36a808d02fe16f42998ab50a0207340a5874301ee3494642803906b20dea07bc5bd0a0207346fb8cdb0b0a1df46d780f705ea0d5c1ac84c10072051c24e85fe829705fc04685bd0dae1b540a58e0d1d0626ca0a5c5bd0295073606b81231035052e0a58e0c82ff02340bf8743039a08642cb85bf0b860e5c29e88370072094c1fb86e7086e36bc2c28601028e278a1cbc6cb0dae20dc33b89e2843305fc04687430dae1b5410c853d190a0dec1ad8359007212ec2fb866d0ef90dee6d7881b116e0dec17a80d701a21b0c1cb437b8752272a10cc6d702fe1b540468e0d1b3a08641ad8cd28433367410c41cd811a1d0c1ab82cd130a0a5c20787e9059a0d5c046874306f607340a3853f190a36bc1d1440f847208cc17e83a7028e27aa0e6c2cd06ae02343a186d710360dec32189d1028e15040e680bc86f7206c4f5829882ff1b5c36a808d02fe38342e185bf0072103c0f8837b05fa155c2ad8cb482ff1b5436b8e0d0daa02340bf837b02970ea440d88b701a2368c5fd814b095e003a1d4c0290b0a2b2a0bfc08d02fe37647338e830ef905fe046842f02fe206c32183a908420a7c5128296875314f433882d11d461bb414c8e670bea0ea44f5417f8daa1b5c046817f0b2e16fc2e188c7007236ec706840f86d22f840f88d0f13220a7c14b82d30fd505fe36a86d71c1a023436a86d714762aac1bd88b71932103c10c8a6d159217c4687817e95570dec45b8c99081e08640f98ac90efa17c46878eb29477023436a86d7085e08642c4877d03d617c46ec8cf9116e052c5fd8a3a8be32aac3be43f78e8614f453389d11785094e25e85f11b5e) (ReplayFast.packedGroup 6 0x134446185a10b4a0dcc19b821d0a96065401d8837004316842d282ad17de1db43b9878d018e2134133896502a600843b3415386060e040ff82e2804300842ba83c902a6271a0cac03709d21b0411f8db506e60cdc315821d0066003c324842f02a208641f2864b08261fa46248195106d06f618188fe832b1314156807500e62fbc01888df0eee1e843b180150c4625940ca81bd163a0f22311c84710162b7c0de88fe89f7002c26c864889a313a40b488cf098a35d411f86c1127a19220cfc4c509d205a46ba8373047608fc19b86c103ca00dc450882f108a099c156828d00d21344005819e89a305a40f28d75047e134411d86c1006600dc26c819f9b6a067c5b844d98782249a268c6c10c91060e72f86d282d3366c2e881830d7a05a404684d107b6199444444d189a2060c3b28169011a105c63687390e6229fa268c18302d2023420b8c6d0e6217442cb8887170a105c0468c6d0e62130c39c86bd0eca2bbc49a44c38cce101220bc08d0d7a175c2ea85d1047e08ec2178d0b0d2219946a7416983061d942e881690972105c4ad8886882f05a40c187650ba2105c69b837d119e08742cb889f0986060c0b484b91189130e2bb8a5313ba2cec4f385e70bd2122c2684417830605a425c8765082e228426c88c8882f05a40c184b90ba21d9420b887b10862ffc443441783061744467841689731cd468b41698b2e17440c187650c4634dc0b488cf0e9a34c445a84c309720fc41f7866d10b213ec41f466d909a157c41d870b12a105a6311816902d71b64469416983061d942e886231a6e233c10e85970cda0a0c1b988711372216442b885d098a2cec4f383f104c20f94034891f13661f740b488df14662f1c4fa89fb02d62c720b4c9e700d22a9c59d83f10f92131410e810500e217b43f98d2f101a2c6c47f8ab10ec205a45a849b9830619b42cb87650ba234dc1bd888307ca0dcc141821d13ce01a448f889f116a0fc43ee89b31196098459786b3146526ce1508deb15b11f76262803b16fa003c27183c50fb921c60c18765109919b62cb81830eca174469b821d0cda21c44d98857104e217426289e704ce01d403b8c2b178d26ce43885970ba208740c187651a6e19b444188b5106e1cb41f883ef055a099c50748db913620bc1f883ef0abd21c62cb85d106f519b671c88491086209427984f500ea01dc5e3860f04d2313a311c8c30306174446786bd0eca165c430884d06f60f946858893030a1cb441b82ad07bd105e35e859716760f9433641838306105c0468739193d105e46185d11106174420b88cf0c461df645e8ee1118a22d4262893913ba191e13886f08c47165c0c185d1082e1b6451e89e700d217ac6a6873506ca175c2ea8d988bd71cd41b2832305ea08f438944178ba2220c2e888cf082e060c2eb85d50b2e2cec1f281cd194217aa20bc183194217442cb84168bd719847064417919e227c4628577082e315a268c105013a04da261cb3b0971060e0c186d71caa060a1a0c4d10da20ab41a08a0e833f226442286050da6099c261882e8307230c2e88183033e104c46785970bd6220c45e8861116a2cec311889f043a09941318bc7141a1b6477046238ba238ec49c45eb919e234c2ad812d947a08741b7889f1c76220c45e8861115622d41bd8aa715be13d449f82b90d2e17ac09680690ece0d6c4018773103a34bc60a88368307060c360819f0ba2175c2ea86231ae225d46138db28c4738ec45e88ab09bb21341fbc60515d1060e360836f0e261d3436c88c306de067c2eb85d507ee192c0c143f78d82067c20985d1119e08742cb889f1c76220c45e886111560dec56f8cff05721a5c1f285eb06b6074440e435b82e231e426e8e1483a319a4323418383a20fdc0c1419f8ba20d6c0cf855b902621320cfc5d10b2e067c2b388cf1cb6227c20bc873082e0dea0cfc5d50ba21b041ad819f0e9a1c4c19b823f0c92102c1e08563017e2ae4311419f833e174436088cf0b2e156c31f419f8db2174436088cf0b2e19ec0cf86490ab70f941bd435b8bae17542e8859706de0d6c3608d0f119e156c14f89e91105156e461883704be220c26288b5127221c22abc6e511690d6e1b787130e9a155c1ad855a8aaf24142ab88da8ab717442cb8883090f22d43e4887286b7121c1b787130e9a0d6c37a82f4890f0dbc243874d0e25121e1b78713158601543be84870ab61bd461b477d9b561df2394cd170e5125de0198037085e377a432c8650ac924961b88718923f0dcc75446438d7a190a472c659103922261ad868a8c87190c38c486589460f04452482185aa2ab240dc36f1411079e0f38c2e8fd72314186884c88df11d423785e68fd319a4652443f8cea006c21f477d990236fa387c3650d7a1c5a386ca6b0e220d9c3a646e7997e1584206811d12851b9632988728dbf0f8466543418682238a365c38d17751b0e01c81ed177a0bd233bc9b9118512062e880370812068c6e684808cdb297c685465f8d8235d4321c71106ca1d3231ccd4b1189188e42889f110c9108621080388beb04f450c45f1833e030a233c7f108ce22940138d4683471afc0d144c386e63a42257c3731b65120649386230902003a24ec9eb053d114e2ea897a88531ce42eb8ca2880b1ae465242d183420b4468c8a5c81ef03dc1e081cc87bf21344b288368297))))) (q (q (q (ReplayFast.packedGroup 6 0x59c4e3885483ff05a401d817700721c5450381ff1092217440b8cef046a0b3c3ff41ff8de6072a0f3c56518e61a3a0dfc6f3197d067e0b4803b1bda1c620bbcded1bbd008636c8169007605dc02a81ff0d6a234c46782690d4a19f437e854b106e21840f381bf098a067c01088b4837f13140cf8849107e211c12681bf19c60864471826b1af9079e0f3889a83ff07fc0b480db007609a41bb81958e2206463798d7280430ab4126821912ca06540c8862d00422cea10cc339067e237c3bb879d0431079e42288590586079c13382ad03220a2a19dc36d188611f401c426984d201540b4833b06b71aec51a433b86760dc41acc03b00710cee1348d8b00a9031e35d80c684d3015413486bb0076092c0b4803b0e2a00e41df80d71dc6003c46086f7087109a60b480550076249401c80c788c223040f5868c80ab230c44180c700aa22d4262889f118a15dc5f988bd0c8e24e210fca3d11a618c445a40c7818e015401d81690676087c4d38a1d0d7e09a444f8bff109909a61348038843f0cec4678883113e22f42bb84c509c220dc12f8b3700c21a6434d8c4f0ed6184410f426986c6035c13481c9034e0e3219dc055118909de3b587670eae09dc03a8ba684d3035c484400d86b2035c00688a4818f0154134886080ab05a406380550db2281c1ee816b8e6a126a02ac8bd1106015442680c71025015619d8169018e0d6c45a88cf18721a9425584a102d60db4500895510e6061467e829f00d2015437c435b82d200ec6f68cea815b09946274055815a02c422180550879084610881f68677230c37788cf0676227444088350cf2131412f8aa70c490cee4418837018e071e0e388b4860718dc14583ef192d09361f8824c838f182c64440c7807605a4063873501c31c544bd8b8e818f233c06381c7113e220c461884d117a38ec43082830c56232c15c8261152a0cec62786b30c0a1844309880304f622ac1798059103a1d4c5bd877f0f8615d403c89df18f6038427b42f391ae06840618de51251030e0d080c284db09b447742778ee61d4403a8c7a838f1b640638883109a22f441b81c7115509362d08b3a838f13140c4c26715d504ce0e38830818f05a401d80c718720db417940c78db20c0c1b8803b049a00ec181833706e204cc20988cf04ee227c44188c310c222f441b88ab103a092c063848917de196434a8697191e0d6c0c487ce84ef00ec33483fe82670c0c19b88cf10c2227c46188bd1c7622ac43988d50c0a0f3c32b892f1cb6138c0b8817304ee15d41c185e50266108a1efc883117a20dc45586051911069638881a5001e066c32484a307931bcc2ae41a5872e0694210434191862394455430382d21c6401d82f390fe093635f8038848f230c455865710e507764748898807705a401d808d1aea34d401d816903ba023401986c1029635d411f84fb0e2200dc23386e10a0107760b4803300760234360814b1aea08fc27d803703ba25dc5ea8d0a83bb00dc01d808d0d8205a46ba823f0066052c27d8db505e500ee01d88c28307099c0a9c307168900ee0c1803b025b213444f8bff118900ee0b4803b0d7a04b201dc183006e05a401d81dd11ba1cd41238153117a22d430586d9116a13c435288d30c5e0f944a1806901121be20a9c169006e060c01d81dd11ba1cd410e8033113e22d44268861117a20dc396860b04ce0ab473d86d307be0a340c780691622250c28087ab0606229420680bf0a72054c401824d17190c0e00584d885872114417833910b1091e28481fb1d1214041fc846683bb00ec0c18033006e05a46ba86c119420cdc1b9823f09f6119c4528943017e100436c88ab109a218445e883710e618144978267055a1b4c34a82e705da1324102830503b900ee01d88828307060c1b7803b006600dc0b4888314d61c54687823d0e9a1b2c1b7803b0eca060c161888314d61a940b488b7006600dc4628ee1117a20dc305825f0da61bc440482ff06321a643618767001e2c4412386e514e50b0e0b481e51169060e1b781690e2a1bd40c1424787f23632096cd350e3100ee0b4803b0c8604b412384e90ab509a64628ee11389091e01d812d0eca13a4467877c833f16945fe412d807605a432f40c7855a0b0a01dc03b09d204b40638861109a12e4409412d82d2031c430836f0655031e36c803b09d204b469b84c5119e08740b486fd0a96234c0cf86bd09e2079c45a884d106e0ab41338a470042031c27940218b420ce42af80030041086626284e9108e20943018adf048e30d41348c97178e0f2c45441e7898a226c422889911b6180c2798c49127e23320cfc4e90076156c096c8c30db20dbc3b2837d09d200ec467821d006600dc4698a3d04321a94687823d132204b40cf862f07ca22f40f38cfd053e0bf404a8ea3016202b433a84411c45079e1be88d5147a13140cf81bf127e227c2d2883711561ddc64b81e6833f22cc4538695033d08661b781ff82d21c620f3caa70fb1067e459889b114e16942d08697154e2402096c4e9090e104c0964195837e157a0c1c1e710362412063c3ef07e20d0448b84f4807713a4467821d006600dc0b48d7503ca1b046508373047e131427d8db50076216c42c883f10c6209c13380c707ca13cc62485a50b4201d42b640c79a16060a01dc4e90d8205a46ba823f0066079427d88cf033e) (q (ReplayFast.packedGroup 6 0x22dc02383e5118a29ac35288b5106e182c317864b0caa1b9440e886106de29ac11b831504be1acc40180191889011e00385c1128607a427f403b8076156c00385c100fe13c4120823d06e600ec399873b0e362eec14f82fd05fe01a405f80d1066a07f446188c51106143c26284f7116a011c1f788bd12721bc4404826317ad01fe44188370076071c45e4055800e1ccc462402d898a143c627860d0c1e09dc01680e48077001c3998033006e17040f286c11aea08fc27d8db51c19001e003871b007601540468c6d0d6a1c4420b8d9a80ab01540038e0f0076001c6cd89a280ab001c38d803b0e5200ec00384b90ced00ee003871b0076174438887150486033c01c8d6902960d7433b403b800e1c6c01d8055011a114c03f803908522bd203fc71b193e2bd202ac03b1c1e001a01dc0070e3601fc041803b011a114c25780388077001c03f8055140e175438d83630e2600ec36385eb0ab5020e2eb8a4280ff1b5402a86d90106029403f83dc814b001c38d8453174a1c52041c07f00aa00ec36c83dc8077175c2ea803a80ff01fc0b585d50bae17ac01c407f8296015633b80068077328401c4007800e05a4046807f0d6a1c4439c8ddf00aa052c01d80a5179a32b404185610a0202bc37586408107001c0a5803b02d2023403f8ddf0d6a1c4439c8055014a0ddc04186650c8210d4057c3bd16aa1a2a052caa502ed020e0038169011a01fc35a814b1bbe2db401d80830816342c31f8abf02c61a2a03fc0070dae01fa041c14b011a114c39c81a280ff383402ac6d5000d00866e38c66800f001c461400d806a1202003c00700aa05a4010800d1ad229ac19b884d04b62312003c055001a008401d816900fe0cec1b68c39116e1c545d784a7095612843a6855d0aca250c27f856701a2022428485950a9211ac24284130106185c47381511006017c2708b370992001c273408398721a9421f821f030a339a03fc055001a05a41ad8055001a00840b4807f06ba29ac45b8baf094e15742b2856701a21654235848508e2054445a88c5117a20dc30586f104be1b4c4048319139d01fe010816900fe250c03480551b820cdc513847e80ff01540068169095628d202ac6d9001a00840b480550d7611844a78c43018e036c05f83370d1a076c426886104c20c041714055801a00840b4805500fe281c0418d6911ba29ac19b83c90946250c0448e3c810705a403f800d06da30e438a84a7079101fe02a800d004205a401a803b00fe35a446e8ce914d501fe02a800d006a00840b4807f01060ff44a18d8d1756243c2b286f3094e1472041c549098101fe006802100fe14e4689407f801a008441b807f066e020c4a18069144d020e0b484ab09460f24388407f801a00840b4805511a619cc0b58a3d007629ac35284ab116a18c44a184ff1236061405780b1042a207202ac00d00422ebc20486bf128637cc0108169001a10244a184530e6a00d401d81a300aa024c379890e80ab102427f89430d7e00d40418539034a19ec31f400d82d20084006803b0072015460e807f0321022e1e284e680ff00840b4803b0072003402a8c1d011604b4099814300fe05941fc84d50ac20294007811d0196116c280802b084a05ec314414f8a5214843fd412d8042003402a8169007600e460e808b025a0d9c53586a511a6053c1f28191928e04742b081658ace18e20a7cd6f1169050e2a4814282673074043814f12861b9c5dc840c825b022c00681690076008401c8055183a3704091894307ca089409686a511a635ba096c055004205a401d870d0071022e00681690076008401c80550d6a1c3202ac6d902d2008401d8039001a01540968b6d0116048c4a1840d029e0f941ba836711a60594352813282cb05a401d8039032a04b636c802114d61a940b4832b011600ec01c88d302ca02444a183e5025a104c0a78299053e0b7c0c281b10c6a1c84453416582d20084195803b007205944a384ff00d2021c4194165811600340b488d3004229ac352832b0076015401c83e5025a04cc0a7c08717d504ce520814f160a0594317860310b604cc0f7416597ee38fa0a7c84713122122096c08b001a00840b48715007600e437986e6811705a401d8021001a00e46ef819112f900360068169004200ec01c80cf011604b2067c123023e21944a1408b8076008401c8a6b0d8e022c6f08dc71286295c6bb8de2811705a438a8735001a022c45280bf10c221341c589f0811700ec0108a6b02d21b1c38a8039080e251c08e895e80ab23040f58325174623e41258a6d001d003601d8169001a00e2010c05504d2008469b8aa500aa09a40b480211a6e377c19b86b5109e2284467803b02ee022c41c886304ce033c45f88c8819f022c0bb8ddf0072047c19b86b5109e159422381651072099c4318885098a0de454a80cf029d059637788ac829f0c0413c827b15be1f8c40f814f02e605b40cb85670ece072c3a88bdd0336267c1dd414f9abe137a045cb8f1bbd008601082691a71008602a8a3711061b64010803b1bda01540b4803b004205dc4698269033e01fc38a81ff037e10441ac808b108e079c22d8687140e216c38a86f30dea15841308301138e04740658d2302ce0a6401582cf182d022e3528a07119e193c671818501160a7c0078069010a151c0a787f108f61a1c19781650876) (ReplayFast.packedGroup 6 0x195431886cf051e0a2c087860d0c6a2e2c144807300ea2f1c3a887550315085623c8cc70ecd07fe2be8b33026e17a20fcc5910df507be3a086fa83d315bc4f041e78a6225a20f2c4fd024a07320edc53703af100433284ff07120734092850280bb017427041cb9b0219120bcc6d1057e09ea099c8d7080e068433180f1018635dc0078a5702f22eca096c7430a7a299a020c4c71866137c10680eb08ee1d9c01187bf0fc2072c0208271025a04cc36940418006010466641cb898e137c1e3812d89be11dc59b812d0ea1071e2d18599107a001c41641bd860a06f20dfc4650d11069643d88870ad621e20d1c1dd02ca137a0cfc4c510f5032e5a780070195065e43b83cf115d06560ce8ce6832301cc28b8c5083072964501417b875a0fca0bbc8ab11221c8c44f4169911622542b488a282cb292443585270ff5057e580829b053217242e2897482a7097c49641438da62edc14082650ea20c4c3b3413397ba2b82096cbb704c6282c350411f916a047c41b84cd1921047e2cc850b05b6047c4f48298823f142c16985990bc6041c45a87c913ca21cc0348a7b0a8629d408c839301f1041e33382d0820b152c284854310e60f3c2b48df881cb049406740db898e2242067c5dd000e178205cc0070171029606580a509c1032e26384c510f102c6448889f18a2220a052c88b0ad22252041c037006609540eb8975073d015652e81a11a31014e15f826500a5011e25084ad0bfd00ee4588500805b15bc4e0400d820e04141464007800e00340468b59103100360068a37005a00ec00385c1001a287c06587110e2a1af401c83711a6d00ee01680070e66015400685c1008e029401d8d3680ab36e4006402d801a28dc0068055010600b402a80b11cc900b60068055005a020e00385c10e1e0442016c00d00aa020c01680da810734c40418038805b001c2e08a1f019e032c4308883116a213441b872d04ce0ab401640db80aa02c446240cf816236e2065c0070b82258406580390246047c4b589430aca14c466d40b1800e17040588715007204b40034055801a28dc00387330e761c6c00685c1008e0154052803b1106213446288b510c20ae41308307189e180c306860f12a215fc067403b800e170405780a5176600ea067c2790416036a057c6bd09e102966ef837302ed015600385c10eca0cea023c0070e661cec38d800d1b7202ba016c31712a20c3c2bf802c8077001c2e0896b128614c42f98cbf0819003646180070b820034023803b00aa35a43884055917a0034023803b00aa114c45a860b000e170412e8d4c80ab011c00385c1001a00ec02a87111b06303425380070b82157201dc00d0076001c2e080a512c2033c01c40a580aa011c006803b000e029401c884b0106070c41a826710be1cac07240a5814a001c01d88610223070c01c40e58672001c2e08152814b00ec02a800d008e001c2e08715066e37b441b884d139a0c1c0b24047801a00ec00385c11b0e01fc02389610e2200e44958aa3094e250c29a815e808f22f4023800d000e170424d8860808f00ec02a800d008e001c2e0807f1b0e178c37e854b007212244418e3b116a20dc28789390c160ab40728c9707de044427b87db00ee0a143ae86a9014903963958cd501ab1a6434d876a814b143c2628c9706060fbc14384f680ff0db438a40479b0e050a006c133000e1cec02a803b008e218403f80bf000e170400686df007235a4535833713e22132006c07f000e1cec38d85c1001a00e4067811d01aa250c6f18a570149011e003873b10c204cc003803b00fe035c01c80d901ca011c2518ed10ace015438d89c481cb001c2e080e4826722f444180070e76218402a813300760ae4003850f109a0c1c71d86ef0e761c6c2f186fd0a96383434c869b19aa1d9c3eb816902f612240888183116a182c49c83ef04d9060e42686bf0186060a0bdc3071c76001c2e08ded0e321b1c0bd8183903a0984574827b00b2340a0bdc2f3058905a642688371a9a1cb40b2c2670d020b92099c8bd02d6220c003873b10c2059400388b50c16178c02a871b0e7604cc24484c5006a00ec37e854b189e33540b4843307d605444e2857f0d261a6c3b587670f7a1f5c08883ed07de3312088c37b09ee04442dd416582ca05ae287888282cb22f44418055000e1cec38d816502d3159c69f4165800e170409986bf18721cec46a803b026600d421983eb02a2015426286bf000e170438c83371872122439d871b0bc61bf42a5883710c2059418b807700ea2af46d6887319a21a6c3b587670eae1f5c2dd83e682cb13dc57d82908267001c01d85c1075200e202ac055118a001c2e081f9026600ec0a1c453007104ce00385c10e2a04b62c38d7281cb0db461c84a7095619ac76840db86022cac68840b1800e17045ad82430e2900ee00385c1007602c4065ce6d12c102c600385c1007602c42ad80c78d821c42058c03b000e17041b78714807700ec461407f800e17042b088650be613fa01dc03b000e1ccc39d807f187602c44628999109902c603f803b000e17042788241047a30ec399873b177633f417f82a1118a22f443088030d261a6434d8cfb0ed61e6416f86b300be310203fc0070e661cec38d807f015f2314052c84d0e5a001c2e0884d10c2060c41b407f917a001c39d87330b820794019803b06de))) (q (q (ReplayFast.packedGroup 6 0x12c24f41778a8a05da11fc35717f21e94191843707420e8c08d820f130a33bc026800f03ee2cb44d48544839b13a42f18599023e38620afcdd51b85049e1a78a910e0d04163e083f4814b02dc46185150bc613a40828007014904162f188c509d202dc461837d118e38646c840b7820a21cc09385410a7602dc04688b5113e220c2898890824f1b540828873024e220c28680b7011a2244462856f098e1b5c4f088aa824f049c68d80b7011a2244462856f020a0fc444f4127816e0234448810510e622d409381cd047e220c134808905b2057a155c08902bd08fe11f88c6839b20dc05b808d1122131c45a825f0dae262c455412790c2231c05b808d1122306c462411f800e2242082c0b7024e02dc45a8105106e097c36b88ab0c0624b2082c105023e0b6439c8363052e1c543898ab7095a343a08fc11f0a86041416c86d5118a231c0e682ab19562614034889f1696220a155c0b70a86041436b811f039a220c16c88ab116a1d0c0a382ab109a0d5c1ad8297074e0c7c60442ab899a24da0e6c2d90daa02244c2815f1c8d047e36b88ab020a02dc53d812d0e72227c0c1811e820b073459f810514f61c6c69f41cd816e049c2b78b3e820b2cfc40e8105106e0734003889105561b5c45583eb0ade0ec21f5c0b7116a194430183370e36210438943b19a7e2cfa155c81d016e22d40828837031a323c43041cd820a3bac59f88c7103a20dc43082ab01d104160828b3f10c202dc1698315039a0bbc710808d068730cc44842ef99fa0db439b87150e2617342e58d0e839b2cfc43080b7113e0bbc4a08127811a2242082c81d109a1b5c59888aa816f049c44183eb016e0264462873d0209026604c80b707d6049c4418743020b142c44f409990c20fac38d8105118e0c54619889101321b5c42683b1157902de1f583430e7e231409381050e86386444f82d9118e220c7708c5713ba0f1402886d711560f3c43985430cca2d2c59d806907ca02dc31f843b027a12840e6434390c20fac38d8105118e1b544628c1b112202647268107068620da1f5c105118e049c44183eb05a61b5c5b48e3b115621cc28683cf0daa231462b889f0a82041c00f84df09c615bc028889116ee02647388e4c87d72cfc41b83eb020a365c430842b118d0fae093888305b21b5c45586d516d221cc1e783eb13a2199c40e801f054a2e74028865a87d7231462b889e820b2cfc37783eb020a1084177421396b23832082c127000e2244377821305b20ff436b889f1dc20414376866505f50416093821307fa227c00388910dae041445543eb8dde0fac210cb590ed10ff62a082d913a2051c3328667193e070c00f833900910fae44f81271106142c00386ef014b2244462889f0ad601040524213800e224439882131189049e36a81db024e0fac36b897d1c190fae46281db024e001c44882138e361ce439b88611282227a093c127106e097c1f582d90daa1b5c46288ab07fa207400f82a502e2084c71389111739084e093883707d60ff440e82a50425105e28f84de87fb199c0c189d1113d084e36b88ab0daa2314093883704be21cc1fe831b0fd61a7c04c83cf112215bc26384e50da61a7410943fd8d3e09e4378827b02da11e464980ed19e10fae09382a3906e231c4308d97054603a459f412785a614ec58088d9024e27e41f541278a7623642048b01024e316a1f5cde309fa295a16dc127085d060e1f585e305b61b5c45583e11122131c1fe86710e9229c400c818306d2104641b840b992222d21fec3e1112215a41f8c6d705f50f8636b808d07c2395455284c300710fae2f188030daa23147178ee11626224404c8d4a823f047c44141c7905e071c41543e18a76021c635436986d225e2125c4070c7d031e38a897b018e092a1eec36d00fe1c4c25683e10d8e366411e8bbb05fa0c9c02680dc8793292458584df041a1ff21dfc1191b290ee61dc889c877b1aec75a43b990022c4c44743a9833624ea1c9c58f06510e365258038871721f442188570fc62042027c04f001d0dee38981270e210da629b866508022c5425681e486cf0cbc389435b873e33841accc09052d0ce64d381c306710cfe0a3853f0c010cee30786d302b618ca0e5c1cb0c7d0ce62e58038866b34b46988a3f00710cae2e5832a865f12b4067432b8b9a00e2189c4a9024a00e215ac31104fa31d4140826506262f420a1c2b502e219443018621062209f423b83cb0da2050a18ec119022e0a7a18bc9030d150c3e35b8aa8860b0c54632430385922612180c36918490bee4398a4511550bce26f86d703b90b9e12f8d2685c707cc17d42c58c1a2bf2161c407056313fc2e281e58a06079427f42ad8a52200a148c14f1d0d0a1e1c481cc850b3774402852710e909de0928048847735ec11d88f281e3190407886c884e3141c28084010a9109b60a3853f104109ae16c853b0dd909a629d80890a06177c28042038e820ca41d1415d85ce0b942a7815d077211b410180c084b31cec64f411b841e096207cc019160202244f9811b01f1096e06181330342235c4958123053508be380822f0e09095628a85e8849b00e42e58d2a847f131c2d68d52846f032c369420d879e1fd2075c27d04f203ac106831c846b11bc26f42258afe27d210fc98f0d5e125431a42198da21b3432a891b0dfe39ea0c5c18d0562) (ReplayFast.packedGroup 6 0x3b841a18147147202e426b805911061b4c0528873090222d4711860f0c1a32dc62487530b6e1ee2052c0a515390b4618686f10ae611e413082d105b10306098830d0dde001c0608e6506850b660f086d283871cec68b81c281830b641b280c103871cec17581c31581030606088bc86cb030445e82d90e76345a07fc0ff094217f2060c30d000e22441308699125a184c34d80c085d71c4c388836506550b660988d85000e0c3437781690de1030657f868101810b462a684d302aa2f3a060c0c105d509ee5ee86d283d31a7c45541e184163724242413183c2231c098804703d104c609881e183c21bf43778ee10f450786254874303c20234186826104f634a416c89d10dda142429e853305a208343fa87f7098a277c66884e30da6160402c8bda85a309ec3a18261061a0b6437685330a7a142402f850d16e60f8c168883687c723c459a880e85b3199c1f18b73103909ee186826105420b5c16c827b0a2a017c5b144a98952218228ac30d04c209ec3f38b0883c3224436b88ab098e1a4c34e869f061a09845748bb70c0e186c06081e116de3012254c261061a26dc1f144858c362bb2212c59f084911fe3048ca8887b26bc76b8298886f1a6428a41ab8c822f840d541e983d2227a217c3e3112200b60168882877f12f41ec84448763376417a407180e201b4470438b945e0b6c21b43778e720dd63898d550e210dce2548a2e824718fc20485010e32048c21742fb8ad20bea1b8c3cb0c410d6618c820b177d0a9e76688c6842f0d8c165814708e20e8c10b835884ab128c126c7730c2a2e4204ec52d0b32314404e8254846f131c5744213931a14e420081b50cc2021c27f84ad1bad031e39980c683d3224458983e2808f1b5c023415d8ae61daa023c15d167e011c571832a808f2cfc023815d03d21cdc38a82430426347c01c4213806a0efa023c15d008e0cac35e8e5482330bfc18682f51099011e0ae81190e6e07a453380070daa1c540e189b5048600e425d80470bee359c0a2801b0b26121421e411982320dc472a41198daa383468d815d0426090c0f48737049a0ddc59f81191d8617ec2b3837313820f8a109c7370e29057639b836f109a22ac00386fd04260a9c36a8d1b167e1c4c38880cb061a0cdc2cb82370c062234702815c846f1bf411b437390560e2c64d8a7b0fed0a9e39b836f054e29021b7c7130e220dbc19542a7854e098442642ef9bd20dec6f842138daa084a153c73706da0bbc03f871312c20b4c2e6832b0b9608f42a241e988fe0ec439b81e906e60dd4195897b007107a62ad83b10a7a14cc28486d70daa07a42af8541054e146a2afc47f16b214cc119888683d31bf406580070dba20a4416883103d2341a2a0c6fd0a66032c29e85410a12001c3fc87fd041a137c2b786d5100d146e5208337121911fe37e8533019614f42a085090bc611fc43487f700be2cd436b89b088ff11fc39b824d103111fe36b85330dfa032c29e854108fe21b4453851b106111fe29e854108fe21bc60087fe88ff14cc37e80cb08fe156e1d8836d066e1504299888310062a8441b45459b8a36621d8c3b1103110666d9841884671b5c55e40c7818e08cc19545438cce260a29bc3471519148e2e48d0c8a3f18cc116862e8a3b0d1c3e645158d3629bc62f8bb513ad144e2b98a928a1b0a9c5d844fb84be2f8a27ac71d13a913ce07e8594884f109c4df44f1859e13c2143c50309fe021c14344f18112252a26cc5b719ad1356195871681bb037408e800881bb3b2c08e80dc89a31cec4de44c1881213fa211c98f0d5e308a009c3cf0cae1494366862102e205cc0b68b110ebe1d9c23c847309ce108c02f8012855714d415544b9987e04ea05cc663017112be53c868a89570aa412f8c06894f0d7c1b08038894716cc1a38704893704dc67242ab85960aaa12ccbf309be2cdc5e941118e76096408840418ade0102243c10f0e0912060d08c0f05923462126c24d076111fe3018d2088fb05b421d8bb688e3051c16583a682230cac4bd811088df160402e44678afe11dc73144538d62114a232c347149d114e1a2870288871ce453083630e26356c19744418b5230fc2f44041808230c207cc2cf0a7203e221fc26500b209f221dc6cd0da22c6221cc733049a34c420cc32b0e29105620a841909bd10de3988712886b1c944ce43dd800e0f72210c6fd0aa9103609086de860b149421042b7881a383a0bfc2b7060904c600388c681b3034c0bf40cd8a4604c2007c0cd001d034e069800e811f023c007406380c6003a032c0d9001d002e005806481bb002c06e400980120372049c00901250256004809488670dd44ba442b927222f2214c529172910962b489968843131c5d040af806e00cc06780ae86731cec19c440d8e360ce407943ff9b6e007a19ccd3106710ff62d783f180ee279a1f5c8951146166444343e3816e200a126cd3106ea09321b8c73707620dc41b7824c87631cdc38a87130d7a0caa1cfc40502ed0e5e28085070a621032134c4c50a1e2562052c53f0a72227c0528882841f051c29f85f882ef00e435b83fe815714c44d240a98da2013629084e080970984426825f106e08fc39a88c70e820d5c5fc87a50646230c36c86f3130a0a5c026811d14ee08e401c800f02ee07dc0148025041e03741cf839714d22b1405580a907c6)) (q (ReplayFast.packedGroup 6 0x15bc02388c7024604b40be412380ce14f40eb814b112215bc0338047118e048c0bece1f1a7d048e033814b0e862af40be8123106d05f6166835703c20a6414b832101ba3b8c18081ac824702dc40188ab12622072086c44f0219019e05b8066821707341e940678216019c00388911626227a085c1230216019c0038891098e1fbc3ff8c9116c5048e05b81230462042c0a6412380ce05f4091823282fb02dc0ed86d7057504c62858b3b076e350a085c0670216110c6b241198e2a35641b3410b82161b5c03381190dc205f208cc067000e1bbc08c88eb034504660c180670262024400388910bb22b4c68a82970472343c08c87b50e3630ca0c1c0670dc605f619a8abc826314042ec85db1a2a26546cc410b80ce0b4c29d808916022be414d85d90865019e0338283113e231c38f8577026221340a58891098e167461087050e0208bc2a785510216124c3d940678dae019a01fc03f01c60312033c89f02fa224403382fa82fb231c0a5884d011a227c38f826b1ca9019e44f8067011a224405b84c70aee2c2c40140678cca0da436b866500ce227c463871f04622af4726870112fe1a940d540678dae05f40338abc82fb060c44f88c70546052c448859d098e1b5c38f8577106e220c12f850b02fa186445342a58eae1e9a0a1cb7f09b6050a149c0d305ed0a1e251822f11bd09ee3c383a284d7019c411425b81ea037211dc05900c223da118c1c7113d083e0338e5484030b1450741ff8806298a0f7c07d1089079603e884c83c30b344c2835703c2373a019c0370066033a0ecc7770f3e064a0eac32903dd073601187be838f0734441404f8526013a0e0c16f063227fa0dfc69501d5066e7578278832f1a6c34c876683232b5c40f82a5107105de38f817682fb2cdc5b2825f12662d4c307875714a208bc3bb40458cd20e7a021c26711da2aec1a48af317c6301c24c8ae50062011402187a90da6296c17682010d05046e118811a82ef08bc0ff41698ade2242026c4c70ad201320a0c73b0b8e17ea083c2c904b5036e33484010a720a1a064c2cb06c62be204cc50f0a4a21a204bc1f303d6034c06484590055019e09184c30cce1b54083819101b60264096817702fa1b840a086a50c7e19041fd819b032e07040338097037e00a40b4409782963aac02780970fe2158422d85948383064404c8667098605dc0be86e102461b5408380db02821a9431f83fb0c82066c0cb802502d1065e09e8d5d104105060968e2f118e07540968e2f0282231a0bec6d50322026409681231c5e041c06d88c70cce05f431f86a5038e052c0a0417d8cce064416b86ed013229ec36a812d024638bc08380db118e10c40be86a5038105f60c8866705ae1b5c25781d904ae05a63338641033602641fd80db032204b436a81231c5e130c0bb8035020e1a2c11d8b550296034c0b482f705fe1bc420740998cce064404c89d10246041c06d86d5118e05f4426827b140905f60c880db0cce1b5c04c89d10daa052c2178887032e2f14403409981b6048c70c86d5024638bc463810701b6199c0f286a50c7e0f9438286d7013221340988e728133052c0be80990345079636a8e2f038307040eac14b038f213447681c70e0107067178141912e1c0206dc19105ae1b5409186d7118e130c3338369028209ac4e8853b0e360a1c1f084090072021c09e85010176165c16d870102d21a9432081c10bea0bfc06d86f1114621dc0cb84168283199c1b48191020e1b5409188c70986079420384090072083c0a585d30282075415386a50c82066c75585650ac2013c22d84f2854f1b54717884d0f6e0a8e098884c83ab048c0c8866706d200740f28409098600e4083820f0ba6050436a8e2f0296213420382d7175635842b0819b0ace07540b388fb1a9105060a082a2841f083c0a085c9054714cc3a18d94841f1b5436b81a382d2036c1e481a283cb199c1b486d5020e1b5c26189230c7e1adc01c81e50a1214cc107816901b60f2417941838306227a107c9470ba62eac4a28d608323041c09182a282fb0f6c44383eb1675048e0be80b7024505f633386b50e360dd2091c6670d6a083c26185430c82048c0c282a702fa221c540883a82fb0a9c33386b50a8619040c284c30246001c0be8879150220b20bec2a7008e199c35a83770a86130c091817d038e209c417882b0ad604d428b85e882fb011c003817d054e199c26181230322220a153c0470cce1ad431f83e50986048c00387f70ff61fe42cc8e131509083e31f83730715048e35a8ad312fa1b84091417d8cce1ad41bb88590daa228c0b489c4801f003c0154085828e0b2429f866f04da006454e817d010a0efc01580fb01fa020c01c84bb093e083a13fc59d16e909d602f89ac83c31dd406e41878122372a0aecdcb0c9103065c58187130e125c1f940b984ae00aa052c2ff1b9d01f606088c700fa04c4461407d8e3a0c34378847904f60294130807d017222445b0889f101205740f082750da6350461d8e3a84f704c41868261118607a6359880282bb0984052830d0de211e40f08af10da502e6052820b061a1bc423c82d102b90296130830d04fe030409886ef01e61bc423c80ed014a22ac0f4876709ae016413d40a5861a28c409888c3057e200c1548837138e2184130827f01821bbc07986f105c20a9c46380510542) (ReplayFast.packedGroup 6 0xede01b84fe875b0d6c178803880bb15e402e4135900604d444f43a7903a197443943a18e6610621cfc6b50e66115a1cac069010e0a3c6de89a080f3122c26683f50f8e1e1403c8b790aa10e3636984c7023d0e2e15f884d00fa201a1c4c29100710de62db848714a90db623c823a8263166409840c18ca2030216ec35705b9025e564809682bf17c40af41a386da068a1bbc54b0b250dd62b1889086e71584448406580ca22421b4c45d11210d9e2c6889086cb156444840d181a2224206bc0d711210d7e2c5889086b7174c44843438b8622421a0c5bf11210c862de889086231624448430d8b0e2242180c58511210bce230889085e3173c44842ef88c6224211cc45b1121058e4c28dcf072a0d74181829f05fa058c11c81ad0f4a31b400441318ad204c2060c00501810bb615484fa85d71cac1c342dd85960d6a0a6c23102990b6e6a081f485b30b2c1c642c78a5211ba013c027034904be393812e80cf197403341e1858e078210bc73b042d0b3e3938536856f1c94229415f8186057a156c35f1aad075e25381d6853719a424042918a6235aa007c1f3001d0a1639982ee83b7076c0a84271855a07d212ec55d1121094e15c8860833b15944484191973237f40ce8089059e0a6a023c0470321091e0238340844f011c13841f7808e219a0edc047056d012e023804a8393011c12341c5808e0a120d5c047052105a6023867682c3011c5594151808e399208ec04706f103ce02380f2822b011c72440f9808e089a06fc0471c1d037602388a081ab011c3a540bf808e151a058c04705b90256023874480ff011c4644037808e152201ac0470ce500ce02388d2805314dc1178772804f011c14880f903f50086195825c8013011c36d8007808e00245dd836d004e0a7c53b823903ee0584462800712320c0c73280b0800f00244c080bf06da009c14f8bbb0472231400388910dfa008401c8baf0d7e032c61c85970656222c2a8402186da009c14f8009177629dc11c81f70052001c01285931302231437e80350526094c08a802108d230e4065863d07860f141eb84bf006617e4284816909bd00ce02383d480130db4013829f0012058c11c82f103910026013803300120db414c829f0c7606a462a839503550026013836d0066071417e82ff053e2314003840d001206b401b80d51b3100ce02382ff004e231403f83031cca00ca03fc36d05fa0bfc013829f012a01fc20680dd1b3101fe1b68027053e025417f88c5000e295c0d4803904a601fc06ac71b068502561b68007006a00dc00481ad0d7e0e2461c4021881a0084489402786da001c01381db05e9009e003836d012a035411e8c55004e0bdc17f80dd8e362314019c0070685009e023800706da025406a823d187200dc46288911d960374013846901be00cc27e80890786222c14883c5170d037e04a8007017e0db406a823d1872165c46288910dfa171c06581690aa103560e481f7004a037204ac36d000e03540f6809481ab38240044095812a0cac12e807f0e362314058c00702d234fa04ac047000e0db416d8cfd02a2231404a8c3900fe1c6c08e80b101121d341ca8981017e037406f8007111622441dc86f10632035445a84d312720b642a941f5808e230a058c1a5016104760238dbd0e9a04744ae40b180d2001c05841a5808e233a04ac047000e0db416d8cfd00d2165c0928ad3065e025462a82cb0e36069456a81f4834b001c44888d115b6215c0d289c480130bd400482fc85b3099416c42df808e0b7a153c0470db5025e04b868a852f011c38d84d51c1d06ae023871303561c6213dc27b074d084615380e082330d8c08c871504220a5c1208ad284231c443da8ad2808f1b54023416182c2084216dc16303b629da097c12f068e0e0a16cc44b089223da16bc2b917c902b60568bc681a7193430182b91b3e32e40b982650dfe18843a983ad131102ce02f8078809f02245808507080e376c57c829f14ae02cc02780d316d5010e52985ed0ecd00064b182670086000457242d38d9a1872168c2650ead0b363978700854f328456940e18e6a328407042a383420c3c2538c0e851b097c6d286d2850f08ac3d940f5869e330201ec03d0ea5002607a800884a70484129426b865a018430f82b484b7336427142338a1e2fcc18884e308ea0f2c3b3875704ca304a107c0910a0d083634b86950ecd080e3b98c59083d078629789aa83b7096c17e41d7859610f20a2c65518a6182c38e84231456317c53781130f65025e344800f83e207ac04b803908aa117c00740b98e820ca410183a1028a02e2006c00d027507366fe8b9883570cac3a641a38e6610e41b783dd0e2a1b0419541838eb21e4a03bc077051a044c4f3417d8e3a25640bbc4671201011e02388c481ef19842008091011e0f5c07b83c28297110459987b2828311040bb412d8c0a2d4a085c603130e147c0ec40038006042a091c8fd199103160c68cce816f14d40a3814080cf0b1c593400b801617ba023c0b70dae011c09180671122131c2b780c5084e1ff2062c123025a1b5c03388910ade131c02380c5079e21ca062c0c510e504b63c086d70246019c448856f098e011c10684e482471b5c02382ba818b149c26f408d8b5a256414385510f120312023c6d7008e0a8a033c20f0119011e023814b085d011e033814b1122)))) (q (q (ReplayFast.packedGroup 6 0x316062818d00d2261c4c9842084df095433e81f70c560bb41984233906e3bac11e88b50c060a3464740b38916123458b4049918e01240fa40558cd20152024c0b303ee0b0c4558861016609540fb8049110619f42328ebb0b5a16d4262884d116a11fc358860311be1b4c3ce826f178e08cc3a940498166220c0fb825508ca18ac33e884d067a01246d340ad91be1e743bb8603098a2edc36980ad05a208ce1e583bb08da1142059c1f5016621820c9c47708f2277a0adc15b032502ce12a81f71156220c71d82530166320c63f8109006622d4301862f056e0fd2059c8ab1106143c5b38bb708ca0ad445a86b10c0602b43b9876d0eee32243698c490f0608cc13280b2856b19f4315810906620d141a9425580620ad412a82f7118d074620081d105fb37f45c942f783ee21844268a11169221345cd859717250b8e45e8e3b09b90b0e4308a1110990ad6463803104aa07dc15a81f510c2094c0fa8033169228f445588b504d638a421a870308fa0adc0d88423068e076215ac23d03ea218456c826b848e22f4455881d0d2e18140b8847d087e18845e88061056908f6200853117260ea433485c91bfa0b0c28181d11d96023c11e8c1f05f9095644188c70dde178c0fa825310c207dc0fa84c50a1e22f445586970d2a2edc12c826b0ece1f542d6825484870f2c1684031806207d2033c30d084e019c190837301760bbc19281eb01ae00e403282f504863a62084c30d021100c601888c682130b8c08440318062218201ec525098a0f9c4f28b3508fe00f2171c6b90d6e0b8c1a1803885c71ae435b82518072035c1b94229898e0f445cf42058b6e0fc2033c32100cd04266b6806706860d0414a4067861a0c1c11c82ef1b5600ac1f580d105c500c636c82b90dde178c0fb82510cfa00c4426833d10e6258c382806709d2039c10281090267232c1c140e780922842033c8730a4a258c50888ab079e1c1433e86ef11062fbc73185b70266180c198804984462f2a018c25103ee019c19b83471dd60d1454b80310db221cc2f188ab079e012407381f38e0225c424a8a2081cf13a42f1875d0fa2039c2dc870081cf22ac1e785e3098e0c1425b8a2107ca312c03bc4291005012629286ef110638ec1f48e6319060cb43b687d30b0611ac6d582f7005500c619b8a970b221bbc35286ff15921b6435288730cfa22ac247803106621f7c30187c9125e082c44186a3060a0c8402483ea80cf09440fb80770db20ae438188731156123c352867d0bc61bbc07384e902060814352821d0d62088c1168dfd116a0e0402782ff1006019c40e81a1061e374c01c83b106d607cc14940e790e622ac1e785250cfa1bbc441835317de398c18681330c061c1445a8597060e0bbc11489db07d501de08e88370db219f437780770e0613a445588730cfa178c37786a501ce040c24782048207040c2518321061a109c1b980bb0472034401c8ead0055039e455887304462a4407386cf0da204cc657420580621f7c65c86a3060a304203bc87311560f3c29288831c760fa45f78e6302661b3c30180770e0504ce4558873125e11e41028b0280ef01dc548833081e3198c0618133048603c2128c25103e9109e190830684a3094426386d90831107e463886103ee3bac41b870304be18546168c130ecd10664398525117a22ac30283fa84a321842f186ef04a61b644398525117a072445583cf0c0a1a5c23e869517920fec12887d487f71b4c439892f04e62cd2168c26305a10fde42683f711790fd65db80ac85ef034417b43bf899a16b465b437784be20da19ec8c7067a21321a9c8c712ae220a0e9c36907f5072e4a4895710f503f601a835303a502ee179825c816f198420081ca80930bbc3444019823e00640a3853f0e762a7405b80bb009203f41bb85cd097a359a05bc53f028e2a7405b80fd067d0be618b82f886cb0d4c658433f8a7200641fa43298e8207e41c9833f097a0ca217cc1eb1d1e1eec1b282f882030c8c0808c6f0d6e1eec1df41cf839e07d210dc257063e07ac10d4417828e103c3dd8063063e311a031c1470622105c11c8daf00c600aa20bc74700720d0c12e440f85e63a3c207413d98de040435b87bb007204f404380d7025104066378ac90d120bcc17782390f7600e46d78292817b02f434440fb8d1235b405ec239005500ee6fe803a8017105c00540838b8a1302031c0d105c6040403182ef06e9002e29c80190832107c05e8039001603ec041441f810e106629c8820882f006433784bb0a7e2a7424f8a82881f0c44206c2f307f70d0412e41f98e822e0412b81f884ef08e412e40bb817609dc2fd43f59a3a2082005cced00150fce0688374857b0af440e43e38f760bda183c30d04b90b062b38bf506190a7e4d783e28367141c14f81a91bf900be017860b092a12444eb89670d0a077c0ac8307067a064c16081b307010fae0328372838b2e640e24255845e0952188c301062200aa1f1cc7100710f8606b834306e50efe1df8038854b1b3426584c904ba111c34281df02b20a921edc34f0ee50c6e18d8b2887830f0454340f1834203c2157c18d055d0f562398c8c8053256401443b38e061ab4167896311bd001646f879d0c0a247422680050766275c4b3865103b10f2602780891d220eb21e2c2cf0c2a1c0a1dfc0d705ed0ee646f8b570da5) (q (ReplayFast.packedGroup 6 0x220c12f8aeb117a028c123804501c600fc1368125027d038e0a480268147009c3a080a3018f052442640c1868600c40ea40a388260df45748af31d9e01a403a880316ba09b43b087ad103a00540b88b1b0371016646383df039e22ac41b8e3b110621cc12f83cf07d2277c27180ed00b211e404685ad07fa054c5ae88df069e2a44384408d8bc61bbc08487d5109a05cc184827880f3009c3a08148809b00440f080a3027601b40c1403f918e20dc426888310060d2448640278db2009a014c42b1169009e0fa80c70052038c01f81a5011a009c56880c0807f218445580c704a601e4014811f02d2056c2638033113e15a40268425166e137c47a89c7025e00fc16b8104807f131c2b484df079608a40ad82d1007e1e2c3e5859b021904be0ad807680f300a407180c700f104160ad812f176e05ec369407982d20414430862b0506047c44f842515a201e444141058dfa2b4406540e3818e094c014811f020a14240d581a503f6038c12f84c70a4222643698603113610041ca8502820b047c263811f04a621844558105025f1b3c11482d7176e181c11d82d304f9031e01480c70872068c4268261025e28f41c640c7818e00a408f8135031229040c8c92d1d4e22aa0c4c7331ac60dbc1958d7f077904d601480c7147a047c263810586ee1b4a063c029073e031c42688ab023e131c082409d9532033a03cc56909be13842cc8df519e6350c04e84cf082a01e2097c28507421afc68a4105917a062441b403f966e00fa060c52111322054060889a807f131c26f83cb176e2b9c01f40a98ad2167426384411aa202a426f854f045e2e5c1d78adc815b180c326842308fa034c3bb80ad1671039e018837306ce00aa071c521105d034e301864d19ee11f41dc40bd96ae237a056c17306e20b42054c575046900fe263803e80ef083434b860508fa2c44369826517a2138c1398e14807f138401f8b42809f01a4113400195e60004034809b044d00c61af8276805307d436c8861009e00c44638e7904a600a444f8033115622d438086030a4218bc23e8703056e2ea45ab80d319fe2b7c5da40298062231c02786a51cf200a433e8253113e00cc45588b50e461abc35880a9015a2e6c03b884c815b1ac435785a90dfe11f46148cb9167102a63918883059e02b2027c6d9009e218203bcd6d017a0d9c19380d106e630dc1d6404f815222ac0148031118e39e40278a11109a038c12988bb01ce072417d8873079e0b3c23e870303e60cdc1a283c911be2d5c03b40e78802041435c86b7142e0eb4107803881c739e446380d584621c02027c0a9115618ac014867d0062231c73c86a501aa038c08282fb10e6123c12982cf066208741a2822301ce0eb41c2884d009e04d2082cb5f12f210040d481a7169a200c4f683ad0a0e38dc048808f03fe00e2071c0311cf202a429086a5115600a4315867d118e1bbc775811d01c60614116864916be0f944398a21091e12cc1988cb90b52322c58140e3906e337446340d58d4a02a429080290cfa00c44638e790dde08c4441855501660f5459d8c8b04a60f9458186490416081c0c281a1036e2072059c64b1306091a054c031113d00a60fa86d9005102362908858805321840188e79118e00a45a48a11006628f444f88bd115638a445a8a6f086a1c0c115872308460b3c46f80050ef6056406981de80531b6401880291cf2231c430889f117a22ac19e884d0d2a1a5c50883c5076619fc3b381bd163a0b9417480e3015100a636c80290062231c129889f011a159c4558861117a09ac34a81b1059e107c278880318c61ba2046c031005203544638253113e1bec17f8dab08d622ac430812f0a42324c43088bd04d6107c2788de710060fec02f817880531b6405984c70062231c46882e11cf200a42b38b3709c2072c4308061068e023444140b38db200c4014856706ce0d7c01581fd1156234473c88c70c56227c4418193149a31f455385a3079e0f2c0598767020a2c5a014c03101aa1bec6d5846b1156234473c8861118e227c44184c5154e22f42d1869700521d9a0c3cbb70452050a0bdc26517a2096a0adc4c70ae2329a0a1c5670b220b0426f81fd079608ea018c6d9006104e61908b98806300c40fa410382260a1a02bc32109fd0126024810300ad04ce0f38b5f02071ae46fe40678642140202bc049030e079a024c40111260bf2018c861057222ac43088c7006201240fb8057067a019a062c5310c9600cc20082b080cf213427485e3160e165c5c988b500ce30fc09940678c061c0c35882371821015e0248255006207dc03380c500ae12242d887010e0a263c35283371dd622d45a681d105be0a7a062c033047a091a02bc05704aa012403384c7115613a4018841303ee1c042cb85b30e06365c1a287770f3e1f145c988b50c06262467186d302f627f40ad40579156012412a8031082607dc3528233018a040c13788b50d62237c3bb87730f1e015c1388191103a03060b8814280af1f14352810300ce131c45584e90bc608a4146881d018204e419685710796138402b87568273090c47f809b02720e1a146c067098e0644121c8ab0c0601dc12186d284df00c412a80490d4a08cc455867d0c5607441988b41103908ce32589790065031641b8eeb0d4a22ac01880490a6209540fb810304de22d406282331039) (ReplayFast.packedGroup 6 0x3e589800e8027007c44f811511560004141802703620b240258013117a18143698005004a38ea002c8bd115600cc5a488b51c5209fc2528b7519ee08ac089800502b20762012c013117a200c15f801f113e00046f380588027009c00082c9009622ac0098883004a00c645a86030739009600080270592200c4558055180221ca009c01f113e200c08a82bf1156000401382a3116a004c42689c906960d34056400f804e0d5c3d28a9717f207c400780d701a200e40158689095a00c2009c027064601140124001803e045400981cf00a220dc4268267113e2aec2d480010105004e4558037117a181400f889f106e004c08a81cf04be313c4418a8f0106016406d82470d4e207202cc8ab0a420724439807708fa1a5c34a83cf0af22f2201bc01f004a19f400f889f022a14840544025804e0c8c0124035875a00da009c0350026007c08a8852808b131c2b487ae806b00d417080130566009c1be86ef016222ac45e881d009605c40df401d98d21eca009c013003e06ac08a889f003a16a42d381cf115620dc45e88030c0a097c02f86d305da31d405e401d839e22ac41b88bd1006097c093805f0d66300c4fd80cd0e0208243558b3c8027007c216801f022a00d45208013003a227c02c85970b520114041c1cf115620dc45a82ed01a501161d48a9f008a2eac6b082ef0339016601a801f022a3afa00ec115003a167475f401d8356131c00e40358cfa007c08a8027064600d4012c08312a600dc1d68a99065e009407d40378176094201ac1ab098e02a400ec1cf113220bc3fd891504be2f7c4fd4013803e016400e8115113e00dc21680350132004a01ac01f022a227c01b803506be004c2cb822709fe2eac1e0819c806b227c009859706e62eac113401390e622ac4018419019a004a00ec01f085a007c00e8059006a06ac08a81cf011a159c04e884d113e11040008836813b007c02c801d006a045401b8ebf0133165c27f850119b62eac0ce408d803e016400e8035035604540e7808d109a227c1a6800110621fbc414805f166a2cac009400189d22aec47683490b2e0002046c115006e02342cb8ebe811b09741b98cdb1d1500d6013832301061bec0808035071e0e443dd8365062d00d601a8027064629b454b8bf9030206bc1cc80fc804b009c191802501a20fcc07382f30139020e013836706be00ac030c1eb05f1016640184c7162607742144051906e08c475e401f918e1b6400f403f8a4a21ca00fc059004e1d040288061007e051c16589f70112007c05584a708e22c946f740798a460e2201fc271007d014601f850900a2020c0e28083004e0b243a080790bee163c05c8d25094d020e01382ad1bf901e601382c9097612f425380b880b3020c01f8061011a01e441b88b5103a1494439829100b2242c426408d810601e44558837117a22d466f881c80f300fc01382710a4a01e2041c03f011a0184284808304e2149401d88730d7210041cd408d807e018428488ab106e22f4302852504be21cc200892d00ad01860b5803e80b3009c3a087bb014501460138099065203e201fc6d9007d012645e88b5109a131c6d8403f918e22ac024803f00c2014401382ab011a1d0445a88030166180c02f82c1016a131c21d8059018205c401c82ad103902d601382ab1006017c3a082c115d2038c426405180a2131c2084051804e1d041868427064203041b9823905de25cc5d58396809322ac01f8061004e014415582a300920aea028c08d00a1028e54b859101c5023606281c880a302342638837004e097c0e7847d0452050c0518a27051601a40c2813310e60f3c271805100be200c0a3853507fe02d2051c837004e1d041a480c6811b009c186842704720752030c8c71156023401f80270e8222f40518033169202cc03086d1098e132423e830d06421a5434b8b111c5208ec10687ed054902ce15f82bd1006051c58681cc814722f42f186ef00c2131c1908b991726200c439805f0d2a1a5c50d80a302f1023604688c6814703bc3ea408d81462d2451e8033007e22ac41b88bd039e097c58c808d186a11f40b984c709921a543a88e2904761d9c1868321054a0c2c16d40a3807e22ac41b88bd039e097c04684c709920c845c981c910e60f3c23e86950d2e2c445e4823b041a03bc16d408d95d622aa01fc08d007e009c3a080a301660912060c30d081902ce013832306ae1e9411f8bf914da0b2c16481f1035a1272051c8ab106e38ec205408d87be22ac71d806080f30ca4439403f918e00fc013808d00f2028c44185ad057a06846078361170a0572051c03f00f202cc4554079811a00fc45584c71106061c013822902b631740348dd1103a05c421f8079109a2ba458d8bd880c3009c45e80610ace2bac02582cb13ea200a046c03f011a028c06088aa81470c34013805901460af2060c03f011a02ce0138741054208fc171408d9156023401f40a38342374460782ad02ba129c18980ba811b0c340138e3b1106018445e810900b221346e58261016611f43698607011a21cc14d881d02e22c6c13e836d04b10236084884d165609841e78e6308f20232030c0270e822bac13080c6807f00fc2c880270726159c0fe88ab039e009c44189c1166e200c0fc824717e6398c030847d17a101660608026807f01640e780270e82231c45588371c76))) (q (q (ReplayFast.packedGroup 6 0x1c40018653007a0064480400385ce12ac07a825f1012017c006898f0d5e125400186cd0996132431b818f0e9d000e404805f13ea138c369857f00061e5a00cc6af084629cc366860d044a011a006c76d0eee1e4c3b1800d19790016164835717da00641b481d3080600141e140078672001a005c0150106005403e884d116a010c0208053106e097c02e88bd127238ec45a8043004e005403e884d0082017445e8053106e03d4404800b0aae10da02ec2d5082d002e16a81470015014e04d801500fa213401381b1116a010c2f18c3d010a220c71d855710e62d94711837909ee080c03486b113360a7200ac271116a014c15e81e505c2207432a804306fa0054463811f0e76085c1ae883712c2097c0c68e7b11060b14483818b09da01d4275810f15220cec3ab87b106a9005604d88b500a60af40f2881d0caa0df402e8837031a070407a84ab043e1ddc127876303760054209803e80bb30f40b540538086009c0b5827105aa051c01f800b8cde002c19f40438086022a023c76f0ed61e6c0294043913e0df4023805d00f23abc04888b5106e2074401814f04be07040218083918e01be020811e80870634147806b00de39ec32a821f069e2c7c3b9824f0432027c021407980f2227a029c17500a61d5a03cc079113e231c0f28091008e0174290857d004e22d441b80f519ee097c0568a8f117a237c03888ff08e62fc401540718632082c0cd402b88d615ec6d784730436179c015859701a202f2007c56f001d017602e811f012201c444f405d80ba231c1be889f014a01b604888c71c9a023405982ff0132037202ec8c7004e0a0c023809106fa227c0a7807d0172213405283570032302c17883690806037c1db40478116227c036808306fa026c03c8091118e227c02388b5106e207432a825f031a39ec0e08a8906a20d3c10f8777026e237c127876311fe06ec02e8ce4810701b404180af012e07ba057c2cb001230f467e80af156e06b41de8ac8812f020c1b1811f0596032403e884319ea0a62041c89f118e020c61e88d10113026c1be8091013208c40a04083918e01b40488e4c80db022c44f806d00f3047c04880718a420102036c08b113e0df404d806d118e0244290857701ba0c6459984410afa009c30b88b5106e02b407a849b192901b616a8097023e0d8c67780d500e200241da8c9d156e02041de806c80e302440f28083011201c403c8261099a1b4c301813081ab0d8c16a8af8812f231c048809701aa30f41188b7481ab07940454097918e022c0f28c3d01aa1a9404b889e81ab024406a40a59b26220a04bc57701ba025c052404582c2011205dc07d01762112070c1fb0081037e1fc8a9a818f144c06340dd8e3a1bc206cc16f0501035e2b789ba818f031c0cb40d389560bb4608406587b20f5c6d786270a3203447738064819b097c15740cb8ace0f82019c33b006501861808061062101666d78058808b045402240c785da12ac12640c58ad61674380822f08822ccc16683308183136440480f519120d640be40bd833a0bcc1f140bb80e2364c42140ad8afa1a6c34c80ad0ecd02e62ce856b129208bc0a540b598be29bc08189d281670d5c61e8dcf05ea29a408d83a4815b2a3c39787010e06169c1ed401986060ab45d9400180020062055c001071500260008008800f000400340a980020a5a051c00103b502760008150813300047704095800203ca048c00101bd0236000809480ff000403f408b80022312044c0011171020e00088a280f30004443407780020cca038c00110a101b6532803880bb14ac00a401d803a255a02cc02b03c60ec2028c1a100a20c3c14a4055908631dc415405181ae02441ad836b063a04a2026c40701b22d1a025c4cd0b5a320c4ac84d9045e0cc2024c0ff0d8d011600080dd189a01fa01ec57f079a288a01bc2bf0a4a202466889f508521b4c1e3826304ca0b443a8876b06320852019c525098a33444f783ed10120afc214806d078e1d44038876706b2147a018c4d902f9009e00082a6804b0c845c9402196460f1c026401f8a6201e2000c1f50db2008401380010e6a009400f83dd0092047a010c021004a009c000801f140e1cd41b18713095a1a9408f86fd06720cd469880e501960b64019889900621ff2019c2471a66226c3ff80318ad227d2012c0270002007c503873506c61c4c256811f022232841088c6d0072039409081631156220c26683f68043009c000801f004a06540104025804e1cd41648118803f000408f883704be0644000883704be22ac013811f0422007c441812d1179007e01380e119421cd435a837b158d000646386d90001004e1e684e6801f2fa43fd40058ace022a000c0270002003c165804b1156007c44f811506fa1bbc002881d1c9a208c15e8171064630f416e88d1038e04ac2f680ea800b009c000800f1156007c44f8283022a06c40098025000a31dc17140258362227c141811509e20012009c0270002003c165804b1156007c44f81150026071c4418031059622ac63b8055109a21cc3828269007a2e22009c1b111560a0c01382a3187a022401988b5109a2f9c3918603075a1404283853907ca0d3467b8873021605b4497400f803e053c40188ab113e000408a802706fa1bbc15f8013048e2074726882302e2003c45e869501d61b4415f805d00ed) (ReplayFast.packedGroup 6 0x4e42bf8803001605fc10a870104161dc43bc8773005e3252001c00300fe0004022400580023bac77640038002231c045889f14522182000c1f5000a000c0888000800b022c00281cf00020af463b81e4800b231c0078005012a002407c804080130014006800f0022025407c8001004e185c00185e306fa220c401881d1c76004c4fa8bc500be119c16388370ace0d5c00a803111fe008c11787910f7e165c25c80a100d2295c00483d307560faa00ac31901b1003e463800f001a001404a8883129a16b400a82cb04922612007c8c7001e001404a8015906e004e12f888302d638ec18d8c89040a0d645f1817c801f003404a8af70002000c007884c80230254726400f8596051c4c281d705ba36a46d781a70602074c040400d918e003400280950002009c331816b1106200c03e884d18ee20dc12f807309562a84176805b00e2241c0c284f90e0216d40bb400d918e001404a80010c5605ac441807d109a31dc41b800d018e012a006c00102d601f44268c77106e0bb4441800300ba22f434d8e3b09de00c2002c005039e0af40008107004d00160028095106e231c006800f1966200a007c095000a20dc463800d0002009c0208213007d003612f8001004e185c27480030bc60df4012832100fa21cc426800d100614bc0f480d300be202417f8319066e0d3c1a882e700261d6c47f879311be002425c8971103a0284331800f00d21a94283870107ca124400a8010802715fc00940158d4a178c3b5875b0f321e4c0ba84b902ae05540538685083622f427380cb1b9500460b3852f1a0a1072007c66302be28542f8824b05262d1a006c53500ae019c2038409010e17bc01d87bb03da3bd417a81671a01002602f812304e900160008027020e0254001894d187a200c6598c3d10060d5c083881d004a0014439805f199201a40d98a571d220132003c1b512de0022001c08b0122003400380010006003c0b2806e801f073c013814d0cc206d420086c10c8a2b4c0c28837009e241a003c00700060244070811e801b00040018ad111a2047c0488040800f000c08f80910002009c10988d10081000e00181cf00020af463b80ab001a07ba001c003002a10b400188d10122005403e8001004e231c1be800700221fec40a887b001e21ac0cf85111012017c26c8020801f00044638003004e01f40038011002a006c00780168023005400088c70006009c468809100fa001c00d828306fa02e400b83a70122200c439881d0462220c0088705045e12c45c187b2802f0df433080bb017e019458784451a1211ec241825d06ea04840674015913e003600188d10112231a003c28318ee030c02a88450d4a13d2001c003057a001c0018015016200340b28001004e185c04688c7012218ac44f894d106e20742be825f17c612ac05681c11b4e22f419b8c9518de3394095827a802b000c036400d800e00040138003011a231c0488661036a1004352864512421c0412083370b2e002405880b704f6089c08b80928013100433089d901ee141a003c003118e026c000802706fa001c1098091113e20dc0fd881d0afa097c0e08a8f17c61b142bd8ce5166604da003c091187a3932001c8c700060004013810700fa185c048862b113e09c441b884d015a15f4062825f117a01c40158c948007231c0008027020e01f406d8663012218ac44f883710e62134056852b117a031420283ad027900060458043000600044018095023e08844268007005900060018095023e010c00a8883099a000410b883704be070c01440018006025408f8015110613340218147116a1c6c16a8009039e20dc12f816b000221cc03e884d0b56270c1ae82010b2e1f94144400185aa0002004c0950e36028c1b1800909a22c341d1825701520cac00640158006010c04a800703c90036024807680130ce4004400580c20012005c6a516922f84345801703d60c42003c35d17590016190837301a200d413b840d00b1000e021837d116a0054001881d03ca009c17080051006002c44180cd106e001c463814516ca22f4006801d0d62320a006c883116a010c41b8007118e2d941be8e3b1382330c2b3800d002f0f842068038801b0b8410e8be10f66284a005c005100622d400182bd03ca0b8440e8655002a010c2f1837d00be0104591811f0642231c0a288bd001a21cc005883704be063460180f5120e087c46f806b16ae2c7a006c05f1646202413a803d09721e3c3c88b1111fe0d6401b400b92da321c148801f07ca0fe45f081f1011e1a9456783b10c5e059c17f8bbe800b22d400182bd03ca0b8440e801500860df40a38005110638ec020811f118e051406088bd106e0b7418f840f00c5001604d88b500060af440e865503ca005402184e90a6a30f441b825f031a070473d8a8b120e01a40878041023e0c84463850501ea087c1f2876d11be18cc3c188ff0d9a01ec2bf84e0800722d4021837d0006073c15482bf1006009c042855710e601f44268007187a231c4418b65077e02d402e88bc800706c400a88b50086178c1be80270c2e01f4426800b1006017c0208809023e231c0018005110638ec4e08b6508ce2f142b3800d002e194c1f68032802f0f4c00b87bf014e1e5425c400d87560fbc26784f70b2e01a41f581990539000e020811f118e202440180270c2e20dc12f80f50956)) (q (ReplayFast.packedGroup 3 0x1400082531dd603a2001c00301ae0012001c003023e000404e8005062a094c3788479118e220c1bf826901d214742c084b5068a002a001c00104a6001418a809d00fa1bc408f8027118e213404c80e90006001c09c8337103a21cc16f88030532017c0348cc88007047c001805101e1001e00180270002027400340038116000c0028001023e027460c400580022182001c1f5118e000c000811d000a022a001c8c70116000412980090006178c000809d116a21844418b6508ce26ec2c084b508ca0adc005c2eb04161dcc0bf8cba801300044308315116a009c30b82830006027403e8cd5183226ec42682b70a3a) (ReplayFast.packedGroup 0 0x7d40458005062a000404e86f1000e000c46340078ade047a001c6fd0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312438 : (runProg 6 (evenMask 217) (s2312438,get4 s2312438 0) p2312438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h42 h54 h56 h58 h59 h61 h120 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u118 := (R u54 Z2753 54)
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
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312438 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4027,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1065 6),Z1780,Z2487⟩,⟨⟨Z503,Z4127,Z503,Z503⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u70 Z1944 70),(R u54 Z2707 54)⟩,⟨Z682,(R u26 Z1482 26),(R (R Z2219 u105 105) u123 123),(R (R (R Z3232 u59 59) u61 61) u191 191)⟩,⟨(R (R Z896 u66 66) u90 90),(R Z1609 u160 160),(R u42 Z2348 42),Z3425⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4046,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1118 7),(R Z1824 u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z550 u140 140),Z4144,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1375,(R u71 Z1994 71),(R (R u54 Z2776 54) u56 56)⟩,⟨(R u71 Z727 71),Z1510,(R u42 Z2235 42),Z3268⟩,⟨Z933,Z1635,Z2387,Z3505⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4078,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),Z1849,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z590,Z4161,Z590,Z590⟩,Z1392,(R (R Z2061 u72 72) u120 120),Z2850⟩,⟨Z775,Z1540,Z2268,Z3306⟩,⟨Z983,(R u65 Z1679 65),Z2411,Z3642⟩⟩,⟨⟨⟨(R u42 (R u26 Z440 26) 42),(R (R Z4098 u56 56) u120 120),(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u57 (R u26 Z1223 26) 57),Z1892,Z2676⟩,⟨(R u6 Z635 6),Z1428,(R (R (R u42 Z2140 42) u58 58) u170 170),(R u122 Z3090 122)⟩,⟨(R u65 Z824 65),Z1566,(R (R Z2325 u105 105) u125 125),Z3352⟩,⟨(R Z1027 u5 5),(R (R Z1744 u66 66) u106 106),Z2433,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1074 6),Z1789,(R u57 Z2497 57)⟩,⟨⟨Z510,Z4131,Z510,Z510⟩,Z1339,Z1958,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨(R u7 Z695 7),(R u26 Z1486 26),Z2223,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z903,Z1614,Z2359,Z3443⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4065,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),Z1829,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨Z558,Z4148,Z558,Z558⟩,(R u26 Z1379 26),(R u71 Z2002 71),Z2819⟩,⟨Z735,Z1522,(R u42 Z2239 42),Z3276⟩,⟨Z942,Z1639,Z2392,Z3524⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4084,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1168,Z1860,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z609,Z4165,Z609,Z609⟩,Z1406,(R u57 (R u42 Z2072 42) 57),(R Z2856 u120 120)⟩,⟨(R Z786 u72 72),Z1547,(R Z2275 u106 106),(R Z3314 u120 120)⟩,⟨Z990,(R u42 Z1698 42),Z2415,Z3663⟩⟩,⟨⟨⟨Z474,Z4103,Z474,Z474⟩,(R u57 Z1231 57),(R Z1902 u69 69),Z2683⟩,⟨(R u6 Z648 6),(R (R Z1452 u61 61) u157 157),Z2170,(R u122 Z3094 122)⟩,⟨(R u26 Z847 26),Z1571,(R u42 Z2330 42),Z3373⟩,⟨Z1037,Z1751,(R Z2458 u176 176),Z3866⟩⟩⟩,⟨⟨⟨⟨Z161,Z4038,Z161,Z161⟩,(R u70 Z1089 70),(R Z1798 u67 67),(R u57 Z2505 57)⟩,⟨⟨Z519,(R (R Z4136 u56 56) u120 120),Z519,Z519⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1973 7),(R (R Z2752 u113 113) u125 125)⟩,⟨(R u7 Z704 7),(R u26 Z1492 26),(R u42 Z2227 42),(R (R Z3258 u123 123) u125 125)⟩,⟨Z916,Z1622,Z2371,Z3470⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4070,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1139 71),Z1834,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z563,Z4152,Z563,Z563⟩,Z1384,Z2016,Z2824⟩,⟨Z752,(R Z1530 u90 90),Z2254,Z3291⟩,⟨Z951,(R u1 Z1650 1),Z2396,Z3609⟩⟩,⟨⟨⟨Z421,Z4088,Z421,Z421⟩,Z1190,(R Z1876 u5 5),Z2651⟩,⟨Z616,Z1410,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨Z792,Z1553,(R (R Z2299 u61 61) u173 173),Z3318⟩,⟨Z999,(R u42 Z1710 42),Z2420,Z3696⟩⟩,⟨⟨⟨Z481,Z4108,Z481,Z481⟩,(R u26 Z1275 26),(R u6 Z1920 6),Z2693⟩,⟨(R u70 Z661 70),Z1462,Z2185,(R (R (R Z3181 u58 58) u61 61) u190 190)⟩,⟨(R u26 Z860 26),Z1576,(R u42 Z2336 42),Z3380⟩,⟨Z1045,Z1763,Z2470,Z4018⟩⟩⟩,⟨⟨⟨⟨Z187,Z4042,Z187,Z187⟩,(R u70 Z1100 70),Z1804,(R u54 Z2547 54)⟩,⟨⟨(R Z526 u67 67),Z4140,(R Z526 u67 67),(R Z526 u67 67)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1978 7),(R u54 Z2761 54)⟩,⟨(R u71 Z720 71),(R u26 Z1499 26),Z2231,(R (R Z3263 u123 123) u125 125)⟩,⟨Z926,Z1631,Z2383,Z3491⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4074,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1148 71),Z1842,Z2626⟩,⟨⟨Z577,Z4156,Z577,Z577⟩,(R u26 Z1388 26),Z2038,Z2845⟩,⟨(R Z761 u8 8),Z1535,Z2258,Z3297⟩,⟨(R Z975 u148 148),(R u1 Z1659 1),Z2404,Z3632⟩⟩,⟨⟨⟨(R u42 (R u26 Z431 26) 42),Z4094,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R (R Z1212 u72 72) u120 120),Z1884,Z2662⟩,⟨Z625,Z1420,(R u42 Z2126 42),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u1 Z804 1),Z1562,Z2311,Z3323⟩,⟨Z1003,Z1731,Z2425,Z3756⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4123,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u54 (R u6 Z1925 6) 54),(R Z2698 u120 120)⟩,⟨(R u70 Z670 70),(R Z1478 u125 125),(R (R Z2195 u59 59) u171 171),(R u122 Z3203 122)⟩,⟨Z875,Z1584,(R u42 Z2342 42),Z3386⟩,⟨(R Z1054 u69 69),Z1774,Z2483,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4028 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u54 (R u6 Z1067 6) 54),Z1783,(R u57 Z2490 57)⟩,⟨⟨Z504,(R (R Z4128 u56 56) u120 120),Z504,Z504⟩,Z1322,(R u70 Z1946 70),Z2713⟩,⟨Z686,Z1483,(R (R Z2220 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u191 191)⟩,⟨(R (R Z897 u66 66) u90 90),(R Z1610 u160 160),Z2353,Z3427⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4047,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1120 7),(R Z1825 u164 164),(R u122 Z2581 122)⟩,⟨⟨(R Z551 u140 140),Z4145,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u26 Z1376 26),(R u71 Z1997 71),(R (R u54 Z2777 54) u56 56)⟩,⟨(R u71 Z729 71),Z1511,(R u42 Z2236 42),Z3270⟩,⟨Z935,Z1636,Z2388,Z3517⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4080,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),Z1850,(R Z2643 u113 113)⟩,⟨⟨Z599,(R (R Z4162 u56 56) u120 120),Z599,Z599⟩,Z1393,(R (R Z2062 u72 72) u120 120),(R Z2853 u120 120)⟩,⟨Z778,Z1541,Z2269,Z3309⟩,⟨Z984,(R (R Z1687 u105 105) u113 113),Z2412,Z3644⟩⟩,⟨⟨⟨Z448,Z4099,Z448,Z448⟩,(R u57 (R u26 Z1225 26) 57),Z1895,Z2677⟩,⟨(R u6 Z638 6),(R Z1449 u157 157),(R (R (R u42 Z2141 42) u58 58) u170 170),(R u122 Z3091 122)⟩,⟨(R u65 Z830 65),Z1567,(R (R Z2327 u105 105) u125 125),Z3353⟩,⟨Z1032,(R (R Z1745 u66 66) u106 106),Z2435,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u54 (R u6 Z1076 6) 54),(R Z1794 u67 67),(R u57 Z2499 57)⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1965 7),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨(R u7 Z700 7),(R u26 Z1487 26),(R u42 Z2224 42),Z3245⟩,⟨Z905,Z1616,Z2363,Z3445⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4067,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1127 7),Z1831,Z2594⟩,⟨⟨Z560,(R (R Z4149 u56 56) u120 120),Z560,Z560⟩,Z1380,(R u71 Z2003 71),Z2820⟩,⟨Z739,Z1523,Z2240,Z3277⟩,⟨(R Z945 u67 67),Z1640,Z2393,Z3545⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4085,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1174,Z1869,Z2647⟩,⟨⟨Z610,Z4166,Z610,Z610⟩,Z1407,(R u57 (R u42 Z2074 42) 57),(R Z2857 u120 120)⟩,⟨(R Z787 u72 72),Z1549,Z2276,(R Z3315 u120 120)⟩,⟨Z992,(R u42 Z1701 42),Z2416,Z3665⟩⟩,⟨⟨⟨Z477,Z4105,Z477,Z477⟩,(R u57 Z1232 57),Z1905,Z2687⟩,⟨(R u6 Z650 6),(R (R Z1453 u61 61) u157 157),Z2174,Z3095⟩,⟨(R u26 Z850 26),Z1572,Z2332,Z3375⟩,⟨Z1039,Z1752,(R Z2459 u176 176),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4039,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1091 70),Z1799,(R u57 Z2506 57)⟩,⟨⟨(R Z521 u67 67),Z4137,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1356,(R u7 Z1974 7),(R u54 Z2758 54)⟩,⟨(R u7 Z706 7),(R u26 Z1493 26),Z2228,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z919 u3 3),Z1623,(R Z2380 u106 106),Z3472⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4071,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),Z1837,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z569,Z4153,Z569,Z569⟩,Z1385,Z2022,(R Z2829 u56 56)⟩,⟨Z755,(R Z1532 u90 90),Z2255,Z3293⟩,⟨Z958,(R u1 Z1653 1),Z2398,Z3610⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4089,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1191,Z1880,Z2655⟩,⟨Z618,Z1411,(R u57 Z2081 57),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u1 Z795 1),Z1555,(R (R Z2301 u61 61) u173 173),Z3319⟩,⟨Z1000,(R Z1716 u2 2),Z2421,Z3746⟩⟩,⟨⟨⟨Z484,(R (R Z4109 u56 56) u120 120),Z484,Z484⟩,(R u26 Z1277 26),(R u54 (R u6 Z1921 6) 54),(R Z2694 u120 120)⟩,⟨(R u70 Z664 70),Z1468,(R (R Z2191 u59 59) u171 171),(R u122 Z3196 122)⟩,⟨(R u26 Z863 26),Z1578,Z2339,Z3382⟩,⟨Z1048,(R Z1768 u3 3),Z2473,Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4043,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1105 u118 118),Z1815,(R u54 Z2548 54)⟩,⟨⟨Z527,Z4141,Z527,Z527⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1988 71),(R u54 Z2762 54)⟩,⟨(R u71 Z721 71),(R u26 Z1500 26),Z2232,Z3264⟩,⟨Z928,Z1632,Z2384,Z3495⟩⟩,⟨⟨⟨Z368,Z4075,Z368,Z368⟩,(R u71 Z1150 71),Z1846,Z2627⟩,⟨⟨Z578,Z4157,Z578,Z578⟩,(R u26 Z1389 26),Z2042,Z2846⟩,⟨(R Z763 u8 8),Z1537,Z2259,Z3300⟩,⟨(R Z976 u148 148),(R Z1661 u161 161),Z2406,Z3633⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4095,(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R Z1213 u72 72) u120 120),Z1886,Z2663⟩,⟨(R Z627 u69 69),Z1421,(R u42 Z2132 42),(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩,⟨(R u1 Z806 1),Z1563,Z2317,Z3327⟩,⟨Z1004,(R (R Z1741 u66 66) u106 106),Z2427,Z3757⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4124,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u70 Z1935 70),(R Z2699 u120 120)⟩,⟨(R u70 Z676 70),(R (R Z1479 u89 89) u125 125),(R (R Z2196 u59 59) u171 171),(R (R Z3208 u118 118) u125 125)⟩,⟨Z878,Z1585,Z2343,Z3388⟩,⟨(R Z1056 u69 69),Z1775,Z2484,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4029,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1069 6),Z1784,(R u57 Z2493 57)⟩,⟨⟨Z506,Z4129,Z506,Z506⟩,Z1334,(R u70 Z1949 70),(R (R Z2726 u61 61) u181 181)⟩,⟨(R u7 Z691 7),Z1484,(R Z2221 u123 123),(R (R (R Z3234 u59 59) u61 61) u191 191)⟩,⟨Z898,(R Z1612 u160 160),Z2357,Z3430⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4063,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),Z1827,(R u122 Z2582 122)⟩,⟨⟨(R Z552 u140 140),Z4146,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u26 Z1377 26),(R u71 Z1999 71),Z2806⟩,⟨(R u71 Z730 71),Z1516,(R u42 Z2237 42),Z3271⟩,⟨Z937,Z1637,Z2389,Z3519⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4082,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1158,Z1851,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),(R (R Z4163 u56 56) u120 120),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1394,(R u57 (R u42 Z2067 42) 57),(R Z2854 u120 120)⟩,⟨Z781,Z1543,(R Z2270 u106 106),(R Z3311 u120 120)⟩,⟨Z986,Z1693,Z2413,Z3645⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z4100,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,(R u57 (R u26 Z1226 26) 57),(R Z1900 u69 69),Z2681⟩,⟨(R u6 Z644 6),(R (R Z1450 u61 61) u157 157),(R (R (R u42 Z2142 42) u58 58) u170 170),(R u122 Z3092 122)⟩,⟨(R (R Z840 u89 89) u113 113),Z1569,(R (R Z2328 u105 105) u125 125),Z3359⟩,⟨Z1034,Z1746,Z2450,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4035,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u54 (R u6 Z1077 6) 54),(R Z1795 u67 67),(R u57 Z2502 57)⟩,⟨⟨Z513,Z4134,Z513,Z513⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1967 7),(R (R Z2750 u118 118) u125 125)⟩,⟨(R u7 Z701 7),(R u26 Z1488 26),(R u42 Z2225 42),Z3246⟩,⟨Z907,Z1617,Z2365,Z3446⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4068,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1129 7),Z1832,Z2613⟩,⟨⟨Z561,Z4150,Z561,Z561⟩,Z1382,(R u71 Z2004 71),Z2821⟩,⟨Z746,(R Z1528 u90 90),Z2242,Z3280⟩,⟨(R Z947 u67 67),(R u1 Z1644 1),Z2394,Z3546⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4086 u56 56) u120 120),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1186 u8 8) u56 56),(R Z1874 u5 5),Z2649⟩,⟨⟨Z612,Z4167,Z612,Z612⟩,Z1408,(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨(R Z789 u72 72),Z1550,Z2283,(R Z3316 u120 120)⟩,⟨Z996,(R u42 Z1704 42),Z2418,Z3689⟩⟩,⟨⟨⟨Z478,Z4106,Z478,Z478⟩,(R u57 Z1234 57),(R u54 (R u6 Z1915 6) 54),Z2688⟩,⟨(R u6 Z651 6),(R (R Z1454 u61 61) u157 157),Z2179,(R Z3103 u123 123)⟩,⟨(R u26 Z854 26),Z1573,(R u42 Z2334 42),Z3376⟩,⟨Z1041,Z1754,(R Z2460 u176 176),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4040,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1095 70),Z1800,Z2511⟩,⟨⟨(R Z522 u67 67),Z4138,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1365,(R u7 Z1976 7),(R u54 Z2759 54)⟩,⟨(R u71 Z714 71),(R u26 Z1494 26),Z2229,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z921 u3 3),Z1626,(R Z2381 u106 106),Z3475⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4072,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),Z1839,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z575,(R (R Z4154 u56 56) u120 120),Z575,Z575⟩,(R u26 Z1386 26),(R (R Z2034 u8 8) u56 56),Z2843⟩,⟨Z758,(R Z1533 u90 90),Z2256,Z3294⟩,⟨(R Z972 u148 148),(R u1 Z1655 1),Z2399,Z3611⟩⟩,⟨⟨⟨(R u42 Z425 42),Z4090,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1194,Z1881,Z2656⟩,⟨Z619,Z1418,(R u57 Z2083 57),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u1 Z798 1),Z1558,Z2304,Z3320⟩,⟨Z1001,Z1720,Z2422,Z3749⟩⟩,⟨⟨⟨Z490,Z4110,Z490,Z490⟩,(R u26 Z1283 26),(R u6 Z1923 6),(R Z2695 u120 120)⟩,⟨(R u70 Z667 70),(R (R Z1476 u89 89) u125 125),(R (R Z2193 u59 59) u171 171),(R u122 Z3197 122)⟩,⟨(R Z868 u2 2),Z1579,(R u42 Z2340 42),Z3384⟩,⟨(R Z1051 u69 69),(R Z1769 u3 3),Z2477,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4044 u56 56) u120 120),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1110,(R Z1820 u164 164),Z2551⟩,⟨⟨Z528,Z4142,Z528,Z528⟩,(R Z1373 u123 123),(R u71 Z1991 71),(R u54 Z2770 54)⟩,⟨(R u71 Z723 71),Z1505,Z2233,Z3265⟩,⟨Z929,Z1633,Z2385,Z3498⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4076,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),Z1847,Z2639⟩,⟨⟨Z579,(R (R Z4158 u56 56) u120 120),Z579,Z579⟩,(R u26 Z1390 26),Z2048,Z2847⟩,⟨Z771,Z1538,Z2266,Z3302⟩,⟨(R Z977 u148 148),(R u65 Z1670 65),Z2409,Z3635⟩⟩,⟨⟨⟨(R u42 Z434 42),Z4096,(R u42 Z434 42),(R u42 Z434 42)⟩,(R (R Z1214 u72 72) u120 120),Z1889,Z2667⟩,⟨(R Z628 u69 69),(R Z1425 u90 90),(R u42 Z2135 42),Z3052⟩,⟨(R u1 Z811 1),Z1564,(R (R Z2323 u105 105) u125 125),Z3328⟩,⟨Z1022,(R Z1742 u66 66),Z2430,Z3773⟩⟩,⟨⟨⟨(R Z500 u3 3),Z4125,(R Z500 u3 3),(R Z500 u3 3)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u70 Z1938 70),Z2700⟩,⟨(R u70 Z677 70),(R (R Z1480 u89 89) u125 125),Z2214,Z3211⟩,⟨Z884,Z1587,Z2345,Z3390⟩,⟨Z1057,Z1777,Z2485,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4030,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u54 (R u6 Z1073 6) 54),Z1786,(R u57 Z2496 57)⟩,⟨⟨Z507,Z4130,Z507,Z507⟩,Z1336,(R Z1952 u118 118),Z2742⟩,⟨(R u7 Z694 7),Z1485,(R (R Z2222 u105 105) u123 123),(R (R Z3236 u59 59) u191 191)⟩,⟨Z902,(R Z1613 u160 160),Z2358,Z3441⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4064,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),Z1828,Z2583⟩,⟨⟨(R Z553 u140 140),Z4147,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u26 Z1378 26),(R u71 Z2000 71),Z2817⟩,⟨(R u71 Z732 71),Z1517,(R u42 Z2238 42),Z3274⟩,⟨Z939,Z1638,Z2390,Z3521⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4083,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1163,Z1852,(R Z2645 u123 123)⟩,⟨⟨(R Z602 u5 5),(R (R Z4164 u56 56) u120 120),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1395,(R u57 (R u42 Z2070 42) 57),(R Z2855 u120 120)⟩,⟨Z784,Z1544,(R Z2272 u106 106),(R Z3312 u120 120)⟩,⟨Z987,(R u42 Z1695 42),Z2414,Z3651⟩⟩,⟨⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z4101,(R (R (R Z473 u66 66) u90 90) u106 106),(R (R (R Z473 u66 66) u90 90) u106 106)⟩,(R u57 Z1229 57),(R Z1901 u69 69),Z2682⟩,⟨(R u6 Z647 6),(R (R Z1451 u61 61) u157 157),(R (R (R u42 Z2143 42) u58 58) u170 170),(R u122 Z3093 122)⟩,⟨Z845,Z1570,Z2329,Z3372⟩,⟨Z1035,Z1748,(R Z2456 u176 176),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4036,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1086 70),(R Z1797 u67 67),(R u57 Z2503 57)⟩,⟨⟨Z516,Z4135,Z516,Z516⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1968 7),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨(R u7 Z703 7),Z1490,(R u42 Z2226 42),Z3247⟩,⟨Z913,Z1620,Z2369,Z3469⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4069,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1130 7),Z1833,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z562,Z4151,Z562,Z562⟩,Z1383,Z2005,Z2823⟩,⟨Z749,(R Z1529 u90 90),Z2243,Z3283⟩,⟨(R Z950 u67 67),(R u1 Z1647 1),Z2395,Z3602⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4087,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1187 u8 8) u56 56),(R Z1875 u5 5),Z2650⟩,⟨Z613,Z1409,(R u57 Z2078 57),(R u57 Z2927 57)⟩,⟨(R Z790 u72 72),Z1552,(R (R Z2297 u61 61) u173 173),Z3317⟩,⟨Z998,(R u42 Z1707 42),Z2419,Z3690⟩⟩,⟨⟨⟨Z480,Z4107,Z480,Z480⟩,(R u57 Z1235 57),(R u6 Z1918 6),Z2689⟩,⟨(R u6 Z653 6),Z1457,Z2181,Z3158⟩,⟨(R u26 Z856 26),Z1575,(R u42 Z2335 42),Z3378⟩,⟨Z1043,Z1760,(R Z2461 u176 176),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4041,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1097 70),Z1801,Z2541⟩,⟨⟨(R Z525 u67 67),Z4139,(R Z525 u67 67),(R Z525 u67 67)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1977 7),(R u54 Z2760 54)⟩,⟨(R u71 Z717 71),Z1497,Z2230,(R Z3261 u125 125)⟩,⟨Z925,Z1629,Z2382,Z3488⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4073 u56 56) u120 120),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),Z1841,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z576,Z4155,Z576,Z576⟩,(R u26 Z1387 26),(R (R Z2035 u8 8) u56 56),Z2844⟩,⟨(R Z760 u8 8),Z1534,Z2257,Z3296⟩,⟨(R Z973 u148 148),(R u1 Z1656 1),Z2401,Z3613⟩⟩,⟨⟨⟨(R u42 Z428 42),Z4092,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1200,Z1883,Z2661⟩,⟨Z622,Z1419,(R u42 Z2124 42),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R u1 Z802 1),Z1561,Z2306,Z3321⟩,⟨Z1002,Z1722,Z2424,Z3750⟩⟩,⟨⟨⟨Z493,Z4111,Z493,Z493⟩,(R u26 Z1286 26),(R u54 (R u6 Z1924 6) 54),(R Z2696 u120 120)⟩,⟨(R u70 Z668 70),(R (R Z1477 u89 89) u125 125),(R (R Z2194 u59 59) u171 171),Z3200⟩,⟨Z872,Z1581,(R u42 Z2341 42),Z3385⟩,⟨(R Z1053 u69 69),Z1773,Z2482,Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4045,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1116 7),(R Z1823 u164 164),(R u54 Z2560 54)⟩,⟨⟨Z532,(R (R Z4143 u56 56) u120 120),Z532,Z532⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1993 71),(R u54 Z2771 54)⟩,⟨(R u71 Z726 71),Z1509,(R u42 Z2234 42),Z3267⟩,⟨Z931,Z1634,Z2386,Z3501⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4077,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),Z1848,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z580,Z4160,Z580,Z580⟩,(R u26 Z1391 26),(R (R Z2060 u72 72) u120 120),Z2849⟩,⟨Z772,Z1539,Z2267,Z3303⟩,⟨Z981,(R u65 Z1673 65),Z2410,Z3641⟩⟩,⟨⟨⟨(R u42 (R u26 Z437 26) 42),Z4097,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u57 (R u26 Z1220 26) 57),Z1890,Z2675⟩,⟨Z633,(R Z1427 u90 90),(R (R (R u42 Z2138 42) u58 58) u170 170),(R u122 Z3089 122)⟩,⟨(R u65 Z821 65),Z1565,(R Z2324 u105 105),Z3351⟩,⟨(R Z1025 u5 5),(R (R Z1743 u66 66) u106 106),Z2432,Z3816⟩⟩,⟨⟨⟨Z501,Z4126,Z501,Z501⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u70 Z1940 70),(R u54 Z2704 54)⟩,⟨(R u70 Z679 70),Z1481,(R (R Z2217 u105 105) u123 123),Z3231⟩,⟨(R (R Z892 u66 66) u90 90),Z1590,(R u42 Z2346 42),Z3424⟩,⟨(R u6 Z1060 6),Z1778,Z2486,Z4026⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312438 ok2312438)
