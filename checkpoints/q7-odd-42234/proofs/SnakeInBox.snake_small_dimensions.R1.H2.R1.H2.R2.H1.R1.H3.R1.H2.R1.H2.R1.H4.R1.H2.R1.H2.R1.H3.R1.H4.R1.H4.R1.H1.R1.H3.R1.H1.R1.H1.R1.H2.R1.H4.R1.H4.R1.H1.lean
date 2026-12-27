import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2458747 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293443) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 1105984) (lf 56628003282983) (lf 56628003282983)) (lf 96718788228421268288176160) (lf 9371954918371161194654)) (node (node (lf 647215) (lf 3326251) (lf 647215) (lf 647215)) (node (lf 4094009381) (lf 139649252048936) (lf 4094009381) (lf 4094009381)) (lf 58829174300739) (lf 131407143297191)) (node (node (lf 100615985488019) (lf 3408215) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608782356) (lf 123159932829786) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6107586627) (lf 15906726093)) (node (node (lf 10805829783) (lf 3187075) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 68725987057755) (lf 2072811))) (node (node (node (lf 1597587) (lf 3260685) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 16644104312) (lf 127005875298467) (lf 127005875298467)) (lf 1613893) (lf 141302345490593)) (node (node (lf 663569) (lf 3359031) (lf 663569) (lf 663569)) (node (lf 3288719399) (lf 116560447045686) (lf 3288719399) (lf 3288719399)) (lf 100344827939109294114947140) (lf 15638257893)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835947558) (lf 138553766936676) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14765695172) (lf 69826438324271)) (node (node (lf 15100813471) (lf 57349) (lf 15100813471) (lf 15100813471)) (lf 68723570810909) (lf 139103322218715) (lf 14020102025498287898684))) (node (node (node (lf 581639) (lf 3211543) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582280) (lf 14228267092) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1630279) (lf 7181459491)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 126456320278586) (lf 12819226791) (lf 12819226791)) (lf 7449731147) (lf 1908905)) (node (node (lf 2214830107) (lf 3457383) (lf 2214830107) (lf 2214830107)) (lf 66524279136309) (lf 12617996332616565440534) (lf 140203773452463)) (node (node (lf 11476983971) (lf 14227767301) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 1826911) (lf 141304358887647))) (node (node (node (lf 1679505) (lf 3309861) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 16912621692) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023109831) (lf 129757943210148)) (node (node (lf 12147990677) (lf 3162443) (lf 12147990677) (lf 12147990677)) (node (lf 3557187619) (lf 119860995244116) (lf 3557187619) (lf 3557187619)) (lf 1513254010252525584) (lf 13355929156955920744490)) (node (node (lf 12684861589) (lf 3342703) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 51133398278219) (lf 679987)) (node (node (lf 99517413499043) (lf 16912449541) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309471) (lf 123710025195735) (lf 141304359002361)))) (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 14362402902) (lf 56628540203047) (lf 56628540203047)) (lf 4765294659) (lf 1843297)) (node (node (lf 1695889) (lf 3211569) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 116560312827956) (lf 11879686315) (lf 11879686315)) (lf 12175328513094859710530) (lf 127558852591782)) (node (node (lf 7896026205551422750854) (lf 3178841) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916265447589) (lf 136354072559706) (lf 103916265447589) (lf 103916265447589)) (lf 6241820755) (lf 15906676941)) (node (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 51133398294557) (lf 2089179))) (node (node (node (lf 73733) (lf 3211535) (lf 73733) (lf 73733)) (node (lf 8486322021408760414342) (lf 17046757502) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11953868503918561476612) (lf 1153045214564941984)) (node (node (lf 1712273) (lf 3506487) (lf 1712273) (lf 1712273)) (node (lf 4228243499) (lf 125356540198966) (lf 4228243499) (lf 4228243499)) (lf 14027432133) (lf 15638257833)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579116744491030) (lf 138553901154406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 120960574849172) (lf 13503584176538449985582)) (node (node (lf 2617548835) (lf 1089553) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 121510733455517) (lf 16980484317))) (node (node (node (lf 1630343) (lf 3195163) (lf 1630343) (lf 1630343)) (node (lf 101716168335497) (lf 14630920282) (lf 101716168335497) (lf 101716168335497)) (lf 12027664488512300269574) (lf 57731139264549)) (node (node (lf 1220629) (lf 3522881) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 139650460008506) (lf 1450033) (lf 1450033)) (lf 100949364644900102929465414) (lf 61030211084363)) (node (node (lf 2214830101) (lf 3228009) (lf 2214830101) (lf 2214830101)) (lf 35737953542185) (lf 14430027926) (lf 17248936169)) (node (node (lf 55528088969251) (lf 14630469637) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956087) (lf 53332690034719) (lf 1153061708313116862))) (node (node (node (lf 1417373) (lf 3309863) (lf 1417373) (lf 1417373)) (node (lf 837765199746654370) (lf 100066832859176) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277897) (lf 1892455)) (node (node (lf 7822230220957683957892) (lf 3457357) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691405331) (lf 128657088397396) (lf 3691405331) (lf 3691405331)) (lf 15101206735) (lf 68726792478821)) (node (node (lf 1302559) (lf 3424627) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 52232909905947) (lf 70926621024313)) (node (node (lf 125905692598437) (lf 139271) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833759) (lf 123710025162959) (lf 17249067233)))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 15033491552) (lf 96218610196643) (lf 96218610196643)) (lf 5570617411) (lf 6510338081)) (node (node (lf 1433759) (lf 3162419) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 125356405981236) (lf 12685025453) (lf 12685025453)) (lf 1053962173263995074) (lf 66527500755045)) (node (node (lf 12416458903) (lf 3359067) (lf 12416458903) (lf 12416458903)) (node (lf 101167217803412) (lf 126458870415456) (lf 101167217803412) (lf 101167217803412)) (lf 51132995624981) (lf 139104127590605)) (node (node (lf 14966841503) (lf 3539325) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 68725987057741) (lf 1794235))) (node (node (node (lf 1122437) (lf 3326223) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 12080783412) (lf 26940786663461) (lf 26940786663461)) (lf 15369543875) (lf 6913040483)) (node (node (lf 3422724115) (lf 3391803) (lf 3422724115) (lf 3422724115)) (node (lf 7449600047) (lf 138550679928886) (lf 7449600047) (lf 7449600047)) (lf 15906611405) (lf 16712016101)) (node (node (lf 120407194837147) (lf 3391845) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954168998) (lf 139653681234026) (lf 104465954168998) (lf 104465954168998)) (lf 5839151127) (lf 16040943791)) (node (node (lf 2886000675) (lf 12080021509) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 139103322218701) (lf 1153060608667254972))) (node (node (node (lf 368657) (lf 3211553) (lf 368657) (lf 368657)) (node (lf 8560118005452542083208) (lf 15302008932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13893165251) (lf 13134568226422340206628)) (node (node (lf 10182836931262867980292) (lf 3457347) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11215841098488869093392) (lf 15033172032) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 13893198023) (lf 59930564976683)) (node (node (lf 6241361941) (lf 3457387) (lf 6241361941) (lf 6241361941)) (lf 11511308769138242404392) (lf 8120885333) (lf 1153052362330144976)) (node (node (lf 55528894308389) (lf 15301640197) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148511) (lf 52232909938767) (lf 70927023841345))) (node (node (node (lf 253969) (lf 3424553) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 117659019165736) (lf 1417261) (lf 1417261)) (lf 15637979273) (lf 61029808365607)) (node (node (lf 10256632915856606773254) (lf 3162451) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1482805) (lf 119861129461846) (lf 1482805) (lf 1482805)) (lf 1843409) (lf 68726792478765)) (node (node (lf 6375612447) (lf 3252619) (lf 6375612447) (lf 6375612447)) (lf 33539064487963) (lf 12765570287955624935450) (lf 141303956185273)) (node (node (lf 8412490009117514285188) (lf 11275395112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019321196232862) (lf 140202833862815) (lf 17249018081)))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 15436144742) (lf 127005338443943) (lf 127005338443943)) (lf 13356277955) (lf 123710025212113)) (node (node (lf 1187857) (lf 3391797) (lf 1187857) (lf 1187857)) (node (lf 15906349229) (lf 138550545711156) (lf 15906349229) (lf 15906349229)) (lf 7315497035) (lf 1621353597059760168)) (node (node (lf 101165808402580) (lf 3539291) (lf 101165808402580) (lf 101165808402580)) (node (lf 34638441930803) (lf 139653010145376) (lf 34638441930803) (lf 34638441930803)) (lf 5704818709) (lf 69826438324327)) (node (node (lf 53330676293661) (lf 3441023) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311925) (lf 105180088500219139439820828) (lf 1711438235534458972))) (node (node (node (lf 1105927) (lf 3227925) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 12483436602) (lf 57727649128485) (lf 57727649128485)) (lf 15369609413) (lf 7181492323)) (node (node (lf 5570224147) (lf 3178813) (lf 5570224147) (lf 5570224147)) (node (lf 16040468655) (lf 117660227125306) (lf 16040468655) (lf 16040468655)) (lf 6376005711) (lf 136904835899561)) (node (node (lf 120407194820755) (lf 3539301) (lf 120407194820755) (lf 120407194820755)) (lf 104465886920854) (lf 52232641470535) (lf 17114718415)) (node (node (lf 6644129827) (lf 12482723845) (lf 6644129827) (lf 6644129827)) (lf 1135011022429847708) (lf 8265136760400524181660) (lf 1720445434923434046))) (node (node (node (lf 630829) (lf 3457315) (lf 630829) (lf 630829)) (node (lf 58827831877675) (lf 15704662122) (lf 58827831877675) (lf 58827831877675)) (lf 15503843527) (lf 130307766132933)) (node (node (lf 14295408787) (lf 3342661) (lf 14295408787) (lf 14295408787)) (node (lf 11879686313) (lf 16643981376) (lf 11879686313) (lf 11879686313)) (lf 16040845519) (lf 58830516477995)) (node (node (lf 14832345243) (lf 3342701) (lf 14832345243) (lf 14832345243)) (lf 12416639145) (lf 189124053827670) (lf 1153052362061512880)) (node (node (lf 88255274414894044026257412) (lf 15704342533) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216672815) (lf 69825364451359) (lf 70926889590881))) (node (node (node (lf 385031) (lf 3195179) (lf 385031) (lf 385031)) (node (lf 7315234859) (lf 126455112319016) (lf 7315234859) (lf 7315234859)) (lf 127557309087880) (lf 13208337187768711561254)) (node (node (lf 14429642899) (lf 3391829) (lf 14429642899) (lf 14429642899)) (node (lf 33538661834773) (lf 128657222615126) (lf 33538661834773) (lf 33538661834773)) (lf 5704933395) (lf 13429788191944845393964)) (node (node (lf 4228112407) (lf 3449251) (lf 4228112407) (lf 4228112407)) (lf 11584834534455803985946) (lf 999920078253801626) (lf 16712007864)) (node (node (lf 1368103) (lf 12214919222) (lf 1368103) (lf 1368103)) (lf 35738221944865) (lf 140202699579599) (lf 3195139))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 14227767303) (lf 56628540153895) (lf 56628540153895)) (lf 96718788228421268019740704) (lf 9371954918371161129118)) (node (node (lf 9961593105864873607174) (lf 3457325) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234853) (lf 100067638165556) (lf 7315234853) (lf 7315234853)) (lf 58829979639883) (lf 130857454854342)) (node (node (lf 118208171532435) (lf 3424599) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363446580124630417428) (lf 125358956118106) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6107586579) (lf 15906726061)) (node (node (lf 12819112095) (lf 3219847) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 53332555816989) (lf 2072795))) (node (node (node (lf 1597603) (lf 3293453) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 16912449543) (lf 127005875364007) (lf 127005875364007)) (lf 55530505150531) (lf 141302345474209)) (node (node (lf 1187977) (lf 3408183) (lf 1187977) (lf 1187977)) (node (lf 4228259887) (lf 117659958689846) (lf 4228259887) (lf 4228259887)) (lf 14027432139) (lf 128108608659625)) (node (node (lf 50029725442067) (lf 3342687) (lf 50029725442067) (lf 50029725442067)) (node (lf 11437260579666835947542) (lf 139653278580836) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14765695124) (lf 69826438291535)) (node (node (lf 15100813469) (lf 1105925) (lf 15100813469) (lf 15100813469)) (lf 95507501207548606221221916) (lf 123709890977949) (lf 17249050861))) (node (node (node (lf 1122439) (lf 3227927) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678565896) (lf 14362001425) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630151012419) (lf 106993846205060452603936802)) (node (node (lf 10403094675) (lf 3375425) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 128655343566906) (lf 16040452263) (lf 16040452263)) (lf 6375989319) (lf 16712016041)) (node (node (lf 1946378261) (lf 3506535) (lf 1946378261) (lf 1946378261)) (lf 35737953558569) (lf 122609976533143) (lf 9372022478413690945710)) (node (node (lf 93469629776035) (lf 14228168788) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956091) (lf 53332690034775) (lf 141304358756543))) (node (node (node (lf 1286277) (lf 3162407) (lf 1286277) (lf 1286277)) (node (lf 96218878664867) (lf 17046683665) (lf 96218878664867) (lf 96218878664867)) (lf 8486466157489704943750) (lf 127558718357668)) (node (node (lf 14295474325) (lf 3195211) (lf 14295474325) (lf 14295474325)) (node (lf 3557187603) (lf 123159530176596) (lf 3557187603) (lf 3557187603)) (lf 14027448525) (lf 13355938164155175485482)) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (lf 16711622837) (lf 51133398278171) (lf 203416228479026)) (node (node (lf 125905692565667) (lf 16912523388) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866551) (lf 123710025195727) (lf 17249067261)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 14630469639) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033730115) (lf 6510338141)) (node (node (lf 1302663) (lf 3244337) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 117659824472116) (lf 11611234469) (lf 11611234469)) (lf 12175328519692063703115) (lf 1071984270166769830)) (node (node (lf 10805764245) (lf 3227993) (lf 10805764245) (lf 10805764245)) (node (lf 103915996881045) (lf 138553095848026) (lf 103915996881045) (lf 103915996881045)) (lf 5704933445) (lf 15906676909)) (node (node (lf 14966579355) (lf 3441021) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 68725718605901) (lf 2089147))) (node (node (node (lf 172037) (lf 3244303) (lf 172037) (lf 172037)) (node (lf 8486322024707362447494) (lf 11274616849) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 11953940561512599404548) (lf 9445746397716005126304)) (node (node (lf 1204243) (lf 3522871) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 126456051843126) (lf 7449468971) (lf 7449468971)) (lf 14832771277) (lf 16712016103)) (node (node (lf 10404224882845128286226) (lf 3309923) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015777091751) (lf 139653412798566) (lf 105015777091751) (lf 105015777091751)) (lf 1761367) (lf 16040943847)) (node (node (lf 2885984291) (lf 1187973) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 123709890928845) (lf 16980484285))) (node (node (node (lf 1188959098322862084) (lf 3244315) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101716705222821) (lf 15033171985) (lf 101716705222821) (lf 101716705222821)) (lf 12027736546106338197510) (lf 59930162520101)) (node (node (lf 29139004465171) (lf 3547567) (lf 29139004465171) (lf 29139004465171)) (node (lf 26941189365801) (lf 14227767360) (lf 26941189365801) (lf 26941189365801)) (lf 14027448519) (lf 61030211084331)) (node (node (lf 4093911069) (lf 3359083) (lf 4093911069) (lf 4093911069)) (lf 66524816023605) (lf 122060220711062) (lf 17248919761)) (node (node (lf 55528894275619) (lf 14630821978) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956079) (lf 69825498701911) (lf 2105473))) (node (node (node (lf 1679517) (lf 3326247) (lf 1679517) (lf 1679517)) (node (lf 1053937981860438178) (lf 102265856147496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14027382921) (lf 61029942616163)) (node (node (lf 1237015) (lf 3490127) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 136353669906516) (lf 3959840803) (lf 3959840803)) (lf 15101206733) (lf 59930565189709)) (node (node (lf 2214846491) (lf 3473779) (lf 2214846491) (lf 2214846491)) (lf 34638710399027) (lf 50033349713947) (lf 8658034745)) (node (node (lf 125906229469349) (lf 1105937) (lf 125906229469349) (lf 125906229469349)) (lf 860289795624386718) (lf 140202833862871) (lf 17249050873)))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 15301640199) (lf 100616656707747) (lf 100616656707747)) (lf 5570650179) (lf 6510321745)) (node (node (lf 1695903) (lf 3195187) (lf 1695903) (lf 1695903)) (node (lf 15906250925) (lf 126455917625396) (lf 15906250925) (lf 15906250925)) (lf 5436448843) (lf 57731273498665)) (node (node (lf 12416360585) (lf 3391835) (lf 12416360585) (lf 12416360585)) (node (lf 103366241058964) (lf 128657893703776) (lf 103366241058964) (lf 103366241058964)) (lf 46734814781461) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 3359103) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 68725987057693) (lf 1144052859522465978))) (node (node (node (lf 1220741) (lf 3490067) (lf 1220741) (lf 1220741)) (node (lf 57727112241189) (lf 12214255633) (lf 57727112241189) (lf 57727112241189)) (lf 125907840311491) (lf 7181475939)) (node (node (lf 5570207763) (lf 3440955) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 139650191573046) (lf 11879702699) (lf 11879702699)) (lf 8707854109071898132676) (lf 1908965)) (node (node (lf 102814874558611) (lf 3424613) (lf 102814874558611) (lf 102814874558611)) (node (lf 104465954168982) (lf 138555109113976) (lf 104465954168982) (lf 104465954168982)) (lf 6376054855) (lf 17114718439)) (node (node (lf 3422871587) (lf 12080685108) (lf 3422871587) (lf 3422871587)) (lf 851282596235411612) (lf 139103322218653) (lf 2089087))) (node (node (node (lf 630801) (lf 3244321) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 15435874321) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14430036163) (lf 13134550210374361710628)) (node (node (lf 10182981046450943836164) (lf 3490115) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11215908654132681342992) (lf 15301640256) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16040714443) (lf 61030076801099)) (node (node (lf 6241624093) (lf 3178861) (lf 6241624093) (lf 6241624093)) (lf 101717107974313) (lf 8120967255) (lf 1153052362330144944)) (node (node (lf 55528894341157) (lf 15301910628) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705591) (lf 69825364451415) (lf 70927023808609))) (node (node (node (lf 385041) (lf 3457321) (lf 385041) (lf 385041)) (node (lf 3288703019) (lf 119858042454056) (lf 3288703019) (lf 3288703019)) (lf 127557309087940) (lf 61029808136231)) (node (node (lf 10256777031044682629126) (lf 3227987) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 33538930286643) (lf 123159664394326) (lf 33538930286643) (lf 33538930286643)) (lf 5839167571) (lf 68726792429645)) (node (node (lf 2080595991) (lf 3375481) (lf 2080595991) (lf 2080595991)) (lf 33539064422427) (lf 12765561280206010400794) (lf 17181909224)) (node (node (lf 8412526037914533249156) (lf 12080021511) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019320927797406) (lf 122610245099727) (lf 1157564759124410592)))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 15704342535) (lf 127005875314855) (lf 127005875314855)) (lf 13624713411) (lf 141302345490653)) (node (node (lf 139273) (lf 3424565) (lf 139273) (lf 139273)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241755205) (lf 1621361843598295080)) (node (node (lf 101165137297544) (lf 3277149) (lf 101165137297544) (lf 101165137297544)) (node (lf 34638307680295) (lf 126459138850916) (lf 34638307680295) (lf 34638307680295)) (lf 51132995510293) (lf 61030076833871)) (node (node (lf 10625612834976808796176) (lf 3473791) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723839311917) (lf 105181121531399715324264476) (lf 1711438235534458940))) (node (node (node (lf 73735) (lf 3277077) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 524305) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15369674949) (lf 6913024067)) (node (node (lf 3422773267) (lf 3195197) (lf 3422773267) (lf 3422773267)) (node (lf 11745452199) (lf 119859250413626) (lf 11745452199) (lf 11745452199)) (lf 7449747535) (lf 15638241449)) (node (node (lf 837756402579759250) (lf 3359079) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 52232641470487) (lf 17114718383)) (node (node (lf 87650737709102135901454371) (lf 12483338298) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022027194524) (lf 9298167940976811278492) (lf 1720445434923302974))) (node (node (node (lf 9887797121271134814212) (lf 3178789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 16643981329) (lf 58827831894059) (lf 58827831894059)) (lf 15503909063) (lf 128108474179749)) (node (node (lf 99516339626131) (lf 3211591) (lf 99516339626131) (lf 99516339626131)) (node (lf 797232803100295312) (lf 16912449600) (lf 797232803100295312) (lf 797232803100295312)) (lf 8781650092566125297862) (lf 13355938164705535475786)) (node (node (lf 10805813397) (lf 3162479) (lf 10805813397) (lf 10805813397)) (lf 136901614297257) (lf 1794139) (lf 1153051262549885104)) (node (node (lf 95119098552483) (lf 15704563818) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672799) (lf 69825364418639) (lf 70926889590849))) (node (node (node (lf 647175) (lf 3244331) (lf 647175) (lf 647175)) (node (lf 3288703013) (lf 128654135607336) (lf 3288703013) (lf 3288703013)) (lf 127557309071496) (lf 13208364209916567142438)) (node (node (lf 12282224791) (lf 3424597) (lf 12282224791) (lf 12282224791)) (node (lf 29140480991253) (lf 136353804124246) (lf 29140480991253) (lf 29140480991253)) (lf 6107619411) (lf 13429788191944442740780)) (node (node (lf 6375596055) (lf 3473785) (lf 6375596055) (lf 6375596055)) (lf 11584825526706189451290) (lf 1810525) (lf 140754200363192)) (node (node (lf 30239321546787) (lf 12482723847) (lf 30239321546787) (lf 30239321546787)) (lf 96716463925156082222497824) (lf 140202699579551) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 56628003266595) (lf 14228185172) (lf 56628003266595) (lf 56628003266595)) (lf 96718788228420168508112928) (lf 9371954918370892693662)) (node (node (lf 1302673) (lf 3522861) (lf 1302673) (lf 1302673)) (node (lf 7315365933) (lf 102266661453876) (lf 7315365933) (lf 7315365933)) (lf 58829979607107) (lf 130857454854310)) (node (node (lf 118209782145171) (lf 3473751) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464594523139899412) (lf 126458467762266) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 102157552558725185994768402) (lf 130307900350637)) (node (node (lf 14966595743) (lf 3375485) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 51133398294605) (lf 2072763))) (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 16912539772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042021443) (lf 1153045214564942032)) (node (node (lf 1319057) (lf 3424567) (lf 1319057) (lf 1319057)) (node (lf 7449485359) (lf 119858981978166) (lf 7449485359) (lf 7449485359)) (lf 13758980293) (lf 16712016103)) (node (node (lf 50031738724379) (lf 3408225) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437233557518980268054) (lf 128658296356966) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14295793812) (lf 69826438291503)) (node (node (lf 1008894837821505680) (lf 1089543) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 95509714830349899919622172) (lf 121510733455565) (lf 17249050845))) (node (node (node (lf 1237127) (lf 3277079) (lf 1237127) (lf 1237127)) (node (lf 101716168335525) (lf 14362484822) (lf 101716168335525) (lf 101716168335525)) (lf 56630687883331) (lf 1876069)) (node (node (lf 10403111059) (lf 3408193) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 136351925076026) (lf 16040583343) (lf 16040583343)) (lf 7449731143) (lf 1925227)) (node (node (lf 4093878299) (lf 3539303) (lf 4093878299) (lf 4093878299)) (lf 66524816023607) (lf 14899929286) (lf 17248936173)) (node (node (lf 1351717) (lf 14362001413) (lf 1351717) (lf 1351717)) (lf 35738356211759) (lf 53332690034767) (lf 17114718431))) (node (node (node (lf 1417349) (lf 3211559) (lf 1417349) (lf 1417349)) (node (lf 129204227498147) (lf 17046839422) (lf 129204227498147) (lf 129204227498147)) (lf 14027382981) (lf 129757741613220)) (node (node (lf 14295670933) (lf 3293515) (lf 14295670933) (lf 14295670933)) (node (lf 3959873587) (lf 125358553464916) (lf 3959873587) (lf 3959873587)) (lf 15101206735) (lf 1071986469458493610)) (node (node (lf 14832607389) (lf 3359091) (lf 14832607389) (lf 14832607389)) (lf 16711622825) (lf 51133398212635) (lf 2039929)) (node (node (lf 125906229436579) (lf 17046683653) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 140202833862875) (lf 17249067257)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 14630838362) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570601027) (lf 53332690051105)) (node (node (lf 1433735) (lf 3260721) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 119858847760436) (lf 12684992683) (lf 12684992683)) (lf 981897982156300482) (lf 130857387475110)) (node (node (lf 10134659209) (lf 3277145) (lf 10134659209) (lf 10134659209)) (node (lf 103366442524836) (lf 139652607492186) (lf 103366442524836) (lf 103366442524836)) (lf 5704933397) (lf 16980484301)) (node (node (lf 12819095703) (lf 3473789) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 68725718605853) (lf 1925339))) (node (node (node (lf 303109) (lf 3260687) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 11275477032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11953940565910645915652) (lf 1153045214564843680)) (node (node (lf 1543675923) (lf 3211577) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 128655075131446) (lf 4228243495) (lf 4228243495)) (lf 14832738501) (lf 136904835915945)) (node (node (lf 10404368998033204142098) (lf 3342691) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107859607) (lf 136355146301546) (lf 101717107859607) (lf 101717107859607)) (lf 6376054867) (lf 17114718443)) (node (node (lf 3422855203) (lf 11274616837) (lf 3422855203) (lf 3422855203)) (lf 139100906021037) (lf 139103322218709) (lf 16980353213))) (node (node (node (lf 1384585) (lf 3277083) (lf 1384585) (lf 1384585)) (node (lf 8560118009301034123428) (lf 15033573472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12027736550504384708614) (lf 59930430971941)) (node (node (lf 46732801122323) (lf 3391811) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622121) (lf 14362001472) (lf 35737416622121) (lf 35737416622121)) (lf 14966989007) (lf 59930565173323)) (node (node (lf 6241394717) (lf 3391851) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 122060220711062) (lf 17248886993)) (node (node (lf 29140078370853) (lf 15033171973) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956063) (lf 69825498701903) (lf 70927023841401))) (node (node (node (lf 1679533) (lf 3375401) (lf 1679533) (lf 1679533)) (node (lf 1053944578930204834) (lf 11274813480) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15637995657) (lf 57731273482279)) (node (node (lf 47832446984211) (lf 3178833) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840787) (lf 138552693194836) (lf 3959840787) (lf 3959840787)) (lf 1712333) (lf 59930565189677)) (node (node (lf 2214846487) (lf 3506547) (lf 2214846487) (lf 2214846487)) (lf 34638710399019) (lf 12765570287955625001034) (lf 8121032761)) (node (node (lf 125906229502117) (lf 1187975) (lf 125906229502117) (lf 125906229502117)) (lf 1144019321196298414) (lf 123710025162911) (lf 141304224751841)))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 15301927012) (lf 127004935774371) (lf 127004935774371)) (lf 6644392003) (lf 6510321697)) (node (node (lf 1695919) (lf 3277107) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 128654940913716) (lf 12684992677) (lf 12684992677)) (lf 5167996997) (lf 66527500754985)) (node (node (lf 828750302433935496) (lf 3440987) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 846777897163456660) (lf 136354475212896) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241820741) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 3383707) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 68725718556749) (lf 2072701))) (node (node (node (lf 1351813) (lf 3178773) (lf 1351813) (lf 1351813)) (node (lf 57727649128487) (lf 12215001142) (lf 57727649128487) (lf 57727649128487)) (lf 125908377182403) (lf 6778806339)) (node (node (lf 1812127763) (lf 3506491) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 12482773050) (lf 11879702695) (lf 11879702695)) (lf 1695823) (lf 15638241449)) (node (node (lf 120407060603027) (lf 3457381) (lf 120407060603027) (lf 120407060603027)) (node (lf 101167352037526) (lf 139654620758136) (lf 101167352037526) (lf 101167352037526)) (lf 6376054807) (lf 16040911055)) (node (node (lf 6644097059) (lf 12214255621) (lf 6644097059) (lf 6644097059)) (lf 1135011022429913260) (lf 139103053717709) (lf 69826438225983))) (node (node (node (lf 368669) (lf 3277089) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 15436226662) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15503777987) (lf 13134568224772871192612)) (node (node (lf 10537312403) (lf 3178821) (lf 10537312403) (lf 10537312403)) (node (lf 11879702701) (lf 15435874368) (lf 11879702701) (lf 11879702701)) (lf 14966972615) (lf 61030076801067)) (node (node (lf 10805813403) (lf 3195245) (lf 10805813403) (lf 10805813403)) (lf 12416639157) (lf 8120967253) (lf 1071986469257216176)) (node (node (lf 88253503491431971867082756) (lf 15435874309) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705583) (lf 52232909938719) (lf 70927023808577))) (node (node (node (lf 647185) (lf 3522857) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 123156577386536) (lf 3020251173) (lf 3020251173)) (lf 114362498449544) (lf 13208364209916567371846)) (node (node (lf 10671546515) (lf 3277139) (lf 10671546515) (lf 10671546515)) (node (lf 31339638579237) (lf 125358687682646) (lf 31339638579237) (lf 31339638579237)) (lf 6107603027) (lf 68726792429613)) (node (node (lf 4228112411) (lf 3408249) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051498) (lf 12765570287405265141786) (lf 140754200363192)) (node (node (lf 8412526040113556504708) (lf 12080701492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356260913) (lf 140202699612375) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 15704580202) (lf 100617059360931) (lf 100617059360931)) (lf 13624729795) (lf 141302345490641)) (node (node (lf 270353) (lf 3473717) (lf 270353) (lf 270353)) (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (lf 7315497029) (lf 15638257893)) (node (node (lf 101165808402568) (lf 3342685) (lf 101165808402568) (lf 101165808402568)) (node (lf 30239992635415) (lf 128658162139236) (lf 30239992635415) (lf 30239992635415)) (lf 12544200348022960848916) (lf 61030076833839)) (node (node (lf 10625756950164884652048) (lf 3506559) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723839311901) (lf 123709890978005) (lf 1711438235534327868))) (node (node (node (lf 188423) (lf 3293461) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582308) (lf 1187904) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125908377247941) (lf 6913024035)) (node (node (lf 5570256915) (lf 3277117) (lf 5570256915) (lf 5570256915)) (node (lf 12819226795) (lf 123157785346106) (lf 12819226795) (lf 12819226795)) (lf 5302214727) (lf 2040041)) (node (node (lf 981871590655615122) (lf 3408231) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558581) (lf 47834326425623) (lf 131407411994799)) (node (node (lf 11208532131) (lf 524293) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 9298154428528259072156) (lf 14093889002892771967038))) (node (node (node (lf 1286289) (lf 3195173) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 16644186232) (lf 58827831861283) (lf 58827831861283)) (lf 127007486173379) (lf 130307497435301)) (node (node (lf 117108525670547) (lf 3227975) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 17046683712) (lf 3691421747) (lf 3691421747)) (lf 1712209) (lf 13355938164705535475754)) (node (node (lf 12684894365) (lf 3285391) (lf 12684894365) (lf 12684894365)) (lf 16711622839) (lf 52233044189259) (lf 811091)) (node (node (lf 99517145063587) (lf 16643981317) (lf 99517145063587) (lf 99517145063587)) (lf 96111964126363120197550110) (lf 69825364418591) (lf 70926889394241))) (node (node (node (lf 385055) (lf 3260715) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 136350717116456) (lf 4094042157) (lf 4094042157)) (lf 58829040083011) (lf 13208364209366475784230)) (node (node (lf 14429708439) (lf 3490133) (lf 14429708439) (lf 14429708439)) (node (lf 33538661720085) (lf 138552827412566) (lf 33538661720085) (lf 33538661720085)) (lf 5839151171) (lf 15906726117)) (node (node (lf 6375858207) (lf 3506553) (lf 6375858207) (lf 6375858207)) (lf 11584834533905444192282) (lf 53332555817045) (lf 140754200363192)) (node (node (lf 56627600613411) (lf 12483354682) (lf 56627600613411) (lf 56627600613411)) (lf 96718788228421268288241712) (lf 9371954918371161194702) (lf 3227907))))) (node (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 14362001415) (lf 56628540137507) (lf 56628540137507)) (lf 1597507) (lf 9371950412022486253726)) (node (node (lf 1433745) (lf 3178801) (lf 1433745) (lf 1433745)) (node (lf 90673421238059478307651620) (lf 12080119860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 118209782210711) (lf 3490135) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464596172608667668) (lf 128657491050586) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1744981) (lf 16980484325)) (node (node (lf 10671579287) (lf 3391869) (lf 10671579287) (lf 10671579287)) (lf 35738222026781) (lf 68725718605909) (lf 2089195))) (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 17046683655) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042086981) (lf 1013431976714698912)) (node (node (lf 1450129) (lf 3473719) (lf 1450129) (lf 1450129)) (node (lf 3154468903) (lf 123157516910646) (lf 3154468903) (lf 3154468903)) (lf 14832738507) (lf 1908967)) (node (node (lf 50031738740763) (lf 3490145) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579666835849238) (lf 136354877866086) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 120960574849172) (lf 13503516619794991923246)) (node (node (lf 1335331) (lf 1187845) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 139103053766869) (lf 17249050813))) (node (node (node (lf 1368199) (lf 3162395) (lf 1368199) (lf 1368199)) (node (lf 128104984289447) (lf 14630469649) (lf 128104984289447) (lf 128104984289447)) (lf 56630687948871) (lf 59930430972003)) (node (node (lf 84672462880915) (lf 3440961) (lf 84672462880915) (lf 84672462880915)) (node (lf 8781505959783715651750) (lf 138550948364346) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449862223) (lf 61030211084387)) (node (node (lf 6241361947) (lf 3211625) (lf 6241361947) (lf 6241361947)) (lf 66524279136297) (lf 14899929238) (lf 16040960209)) (node (node (lf 29139809902627) (lf 14362386518) (lf 29139809902627) (lf 29139809902627)) (lf 35738356211743) (lf 69825498701915) (lf 17114718399))) (node (node (node (lf 1679493) (lf 3227943) (lf 1679493) (lf 1679493)) (node (lf 129204361715875) (lf 98967321215016) (lf 129204361715875) (lf 129204361715875)) (lf 15637995717) (lf 1062977070777794724)) (node (node (lf 117110136348821) (lf 3342667) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 126458065109076) (lf 3691405347) (lf 3691405347)) (lf 1712335) (lf 1941613)) (node (node (lf 8117414157133615939732) (lf 3391859) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116994424628740264) (lf 52232909905995) (lf 8658034793)) (node (node (lf 99517413531813) (lf 17046741118) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833775) (lf 123710025195679) (lf 141304358969569)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 15033171975) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5033746499) (lf 6510338129)) (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 123157382692916) (lf 11879686309) (lf 11879686309)) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 12416376981) (lf 3342681) (lf 12416376981) (lf 12416376981)) (node (lf 103366442524820) (lf 125359358771296) (lf 103366442524820) (lf 103366442524820)) (lf 51132995625029) (lf 16980484269)) (node (node (lf 14966579351) (lf 3506557) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 68725987057749) (lf 1925307))) (node (node (node (lf 565253) (lf 3293455) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 12080021521) (lf 1384489) (lf 1384489)) (lf 14295802051) (lf 1153045214430625952)) (node (node (lf 1812111379) (lf 3359035) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (lf 15906480325) (lf 15638257833)) (node (node (lf 87421711769747) (lf 3375461) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 138554169589866) (lf 105015642742935) (lf 105015642742935)) (lf 5839151175) (lf 16040943823)) (node (node (lf 6644080675) (lf 11275378728) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 123709890928797) (lf 141304224653533))) (node (node (node (lf 237585) (lf 3178785) (lf 237585) (lf 237585)) (node (lf 8560081976655523119240) (lf 15301640209) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12027736550504854511622) (lf 13134568226422340206660)) (node (node (lf 46732801187861) (lf 3424579) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 14630469696) (lf 35737416605737) (lf 35737416605737)) (lf 16040730831) (lf 59930565173291)) (node (node (lf 4093878293) (lf 3441003) (lf 4093878293) (lf 4093878293)) (lf 66524816023593) (lf 6510272597) (lf 17248886961)) (node (node (lf 55528357437477) (lf 15033475168) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 69825498701855) (lf 70927023841377))) (node (node (node (lf 918828892453732484) (lf 3408169) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064422562) (lf 116559507521576) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15638077637) (lf 61029942616103)) (node (node (lf 47832447049751) (lf 3211601) (lf 47832447049751) (lf 47832447049751)) (node (lf 92484965266054652776169490) (lf 139652204838996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 15101206733) (lf 68726792478797)) (node (node (lf 4228128799) (lf 3539315) (lf 4228128799) (lf 4228128799)) (lf 34638710399003) (lf 12765570287955625000986) (lf 1693423836756508728)) (node (node (lf 6641602578041397330052) (lf 11274616839) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196298398) (lf 140202833862863) (lf 17249050849)))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 15435874311) (lf 100617059377319) (lf 100617059377319)) (lf 97322144410151951708749891) (lf 106390194929471084095471648)) (node (node (lf 927837191354318982) (lf 3375413) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218149) (lf 136351522422836) (lf 15906218149) (lf 15906218149)) (lf 6241755211) (lf 66527500738601)) (node (node (lf 87970997764232) (lf 3490139) (lf 87970997764232) (lf 87970997764232)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (lf 6241820693) (lf 1957999)) (node (node (lf 53330676293663) (lf 3408255) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 68725718556701) (lf 68726792364093))) (node (node (node (lf 1613957) (lf 3195157) (lf 1613957) (lf 1613957)) (node (lf 57728185999399) (lf 12482723857) (lf 57728185999399) (lf 57728185999399)) (lf 14295867589) (lf 6778806307)) (node (node (lf 3422740499) (lf 3522875) (lf 3422740499) (lf 3422740499)) (node (lf 12819243183) (lf 116560715481146) (lf 12819243183) (lf 12819243183)) (lf 5436465227) (lf 16712016101)) (node (node (lf 102815008776339) (lf 3506533) (lf 102815008776339) (lf 102815008776339)) (node (lf 855785096552431766) (lf 139654889193596) (lf 855785096552431766) (lf 855785096552431766)) (lf 5839052823) (lf 16040911023)) (node (node (lf 3422904355) (lf 12214902838) (lf 3422904355) (lf 3422904355)) (lf 1135011022429913244) (lf 139103053717661) (lf 1720445434923434078))) (node (node (node (lf 630813) (lf 3359011) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 15704342545) (lf 1400875) (lf 1400875)) (lf 14430101703) (lf 13134568226422339960868)) (node (node (lf 12147925139) (lf 3195205) (lf 12147925139) (lf 12147925139)) (node (lf 11879702697) (lf 15704342592) (lf 11879702697) (lf 11879702697)) (lf 16040714439) (lf 61030076604459)) (node (node (lf 10537361557) (lf 3309933) (lf 10537361557) (lf 10537361557)) (lf 136901614297269) (lf 189122443133012) (lf 1153052362329948336)) (node (node (lf 88255274378863047984037892) (lf 15436128358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705567) (lf 69825364451407) (lf 70927023611969))) (node (node (node (lf 253959) (lf 3162411) (lf 253959) (lf 253959)) (node (lf 4094009387) (lf 125355600674856) (lf 4094009387) (lf 4094009387)) (lf 127556637982856) (lf 13208364209916567371814)) (node (node (lf 12282159251) (lf 3375445) (lf 12282159251) (lf 12282159251)) (node (lf 33538661834789) (lf 126458199326806) (lf 33538661834789) (lf 33538661834789)) (lf 5704933443) (lf 13429720636300764741676)) (node (node (lf 6375596059) (lf 3424633) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051482) (lf 14967087323) (lf 17181909176)) (node (node (lf 8412526040113757855876) (lf 12214255623) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356260897) (lf 122610245099679) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 16643981319) (lf 127005338427555) (lf 127005338427555)) (lf 111063963566275) (lf 123710025113761)) (node (node (lf 401425) (lf 3522869) (lf 401425) (lf 401425)) (node (lf 3288719403) (lf 12214337590) (lf 3288719403) (lf 3288719403)) (lf 7315628109) (lf 136904835916005)) (node (node (lf 101165808386184) (lf 3277151) (lf 101165808386184) (lf 101165808386184)) (node (lf 93694038668630720082395158) (lf 136354743648356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 121510330671253) (lf 69826438324303)) (node (node (lf 123705863954589) (lf 3539327) (lf 123705863954589) (lf 123705863954589)) (lf 68723570810925) (lf 123709890977997) (lf 1711436585126035516))) (node (node (node (lf 319495) (lf 3162391) (lf 319495) (lf 319495)) (node (lf 89464347826474012186542088) (lf 14227767313) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8412670172895966150788) (lf 7181459523)) (node (node (lf 82814444134824463330082835) (lf 3277119) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452267) (lf 125356808634426) (lf 16040452267) (lf 16040452267)) (lf 6375989323) (lf 16712016041)) (node (node (lf 1286173) (lf 3424615) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 52232641372183) (lf 140203773452495)) (node (node (lf 11476967587) (lf 1089600) (lf 11476967587) (lf 11476967587)) (lf 35738356244535) (lf 9298167940976408625308) (lf 1720444884026638398))) (node (node (node (lf 1417361) (lf 3227941) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 16912449553) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023044291) (lf 129757943210180)) (node (node (lf 117110136283283) (lf 3342663) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 117661971955796) (lf 3959857203) (lf 3959857203)) (lf 53331750412365) (lf 13355938164705535279146)) (node (node (lf 14832378013) (lf 3309935) (lf 14832378013) (lf 14832378013)) (lf 12416622761) (lf 52233044189211) (lf 811059)) (node (node (lf 125905424130211) (lf 16644087928) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309487) (lf 105784551419033653416149022) (lf 70926620958785))) (node (node (node (lf 647199) (lf 3309867) (lf 647199) (lf 647199)) (node (lf 7315267629) (lf 138549740404776) (lf 7315267629) (lf 7315267629)) (lf 58829979623499) (lf 131407277777063)) (node (node (lf 14429905047) (lf 3359063) (lf 14429905047) (lf 14429905047)) (node (lf 11363464596172608782372) (lf 139652339056726) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5839151123) (lf 16980484331)) (node (node (lf 10805829787) (lf 3539321) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 53332555817037) (lf 2089213)) (node (node (lf 30239724216359) (lf 524295) (lf 30239724216359) (lf 30239724216359)) (lf 96718788228421268288241696) (lf 8265145767599913156766) (lf 3260675))))))
set_option maxRecDepth 524288 in
private def p2458747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fc355846308e933760e88306981b29044548a44901b2914520880d1153153c526480d9482291466b8a410b82186c6068a31014a028c02e89ab101a03dc1ae80e9023d20360758a41148a13cc05480a5014602144f68061135628d408482dd0042030408f833b147a3374454880d120e150422084790d6e10fc23a4cdd86460f241df8a650f1628e2606c0a50146303466d8a5d06c6047a66dc5511489336605280a3010a27b40848355023d3036522808513da03040848c0d19af154452e4cd58e2e1d52669c7170ce9334605380a306b6326262bc7d718ad333e3a18756999b0d843ba4ccb970a1942664c2210d11331e3c28783147229245efc3c317bd33164cf88c987fe203e40788c899871c6433a4cc18b961eda65fc2e506452d5e5ab8932997b0d5c1864cbb814e028c1ad825499731c6433b4cb78af6149a65ac23107f932ce27e87f499631ba43cf4caf877e0c8a656c7db195132ae3f787b099531ba43cd4b75840619e25b8c6330dd6109c32747f993061fe23fdc7fb084a2dd2440cb71010520164408487100a239a40dc0a9014e018402f873310361c543aa4ca785ba0c8a652c6e30dba12642434c698e3231a2651c36104a932861c183fe975f0d2c16f838305fd206e05480a70fc62eba3fbc81b00b51fd63fb87f4993f0e643ed879c993b020c393882f1242257a64dc25904ba15bc2b681250252121423f8b6c91c3260447043b78836129421f43b5876e01a41da4c998436094a64bc737043e1a12638c46118e13256258806f0b661c52649c02308be1a0c344873704493246256843e991f1cdc3ac4c8d814a02a43168a4c9917017c03080a90e2a1d6a644c77f0f062cd42e38b0892971e7c4c288111296259436d85670ec5321e39c84e70eb1321622c868299071a9c3424c4192f61dba44fc89f18821dba640c5c118a931fe278862498fb1d6c15c875098f708441284c7984260cd263bc21b066931d62f48c7388ae152a638c7350d0531be21d852898db0f4c60c4c6b93b21ba44e84c6987921ee2633c1f90d09319621d852498c70d8c3ba4c6186761dda62fc33b0ef931763cc8c5b978e261262cc65f0f5e148262bc5cb18ab0f243dd4c5392f2240a47fc99511fd2dce5b987b698a30d8c3bb4c4f86c61de25e0c93b125d22fe4ea8bc113a10f7604183dd105a257445f4c4d83d6312e35a86609177260c45d4c4989e22ed2623c1eb0d6a311637e866089770e241bb44b9897212ea621c45b08f13106407897e9247248c418c083100a20c261fc38f06ed30f661787b6987713ec2e1856e98731c8c3db4c3785ba0c0a61ac3570ef130ce2e087ba98631c240374875901e21d2438c97910e130be5e3892e985b064416083f0985730843ce4c29925e194a5e0c02f005a2f02613c707184b10ec32f4c238e1a1c3c0ad806e98131c346044c2196ae226a60fc6310ce9307631886789837086c3424c198b961eea60bc93110dd305622d868298270b0404b4b7396e6264a608c6b10ee5303e3528772981b0d5c3bb48b99132231225dc4bb0f6d0e9645c83a49133262444c4c0b8bc2151a498c98912613026387806e980330043b74c078d7a1dca602c7190cf9300e21b8520914322844ca88c2901320244bb48479302211a600c97712f2231a5ffc6c3179d2ff63dd84c70f712fee041812d105221264c1884897f32f243dd4bf7887a01ba5fac357066521ce1c4879c9017202c4394bf38ec6225c4ca896497e31ccc3a94bef8e2601ba5f6c79d17d725d45f4c989130d2f9e5e3889697cb1f943b94be396ce225a5f0c7d317bf171c3dd4bdd89e218b25edc5eb0a8d2efe5df887297b31c5c3424bd787060dd25eac80f113d2f4e4ba898911320c0a5e8c353066923f640688fc91f3262447c4bcf86c21de25e6c93511392f2e2d68520979325cc5e3c99513252f1649d8972978716043ce4bc18c62194a5dfc96312f5219e4b88866977b0dd4457c811115d2eee16f8bb9805a00ac1814bb788b615225dac43b08f52ece22d868891bb25c446e4bb18c721d8a5d7c7330eb12e0e5c18898975b13d44e04bab8d4a2ea63f88772974f1c6c33a4ba5909a21f64ae887c97470b7c1c782fe97431f343b74b9f85ba0cfc10183030cf2225c49dc99512752e763188650973723844c088d49733198c33084af0e1601ba5c5c4d717151d063a084d7012d2e5e0e28312972b1f343dc4b938c661ba436d4b918c661ba45c486db171f26145c6c99512952e2e162809697130e643e8879a970f18cc3714b8592622e0e4c489749703229c4a0c96312812dfe103820916b72d6c0084b7d838a199249ac80b12692dee19d8b7984060c825bbc54516712dd63fc801096e7204447b4b7190522dbe02d87fb10391fd63fa801096db004402d87f51302206a5b5c32116d325cc5b3c99511412d8e5b1882696cb23845b1c98111d92d861e987b896bf0e643cd4b5d88b615125adc0830ff2260c4144b599052020a5abc80913152d5607f854896a7116c5a8c21b0d112d3e072852496872d0c5a04b4986962a7a5a1cb43169207ac5a6ca9f16970d3c5344b4996860d1c1a281eb14d92d1e59c8b45887614825a1c33b061a2d0659f8a9f06962a0a59fc341068a2a1a59ecaf50aa62c3a59ccb3916762b7c2a98ae2967715542a88af296732bac57d854f1629) (q (ReplayFast.packedGroup 6 0x17d46a04c8d8a9e290247dc97911f5261e35289030b720174030857b191a29843b987cb0fe216fc51e8d67132e26244c38d3d132628c26b3c7f1149a1f945328a3d0f9630646b2c3c31ac132363f58772926725e4499490392061e0c2dc49038b7217d453089030f9632343e78d649207359c51a8a61148a16e42fa857b0a8e03ac4818d6b146135b61e48d689ad71e4451c8d6507a635a451e49039ad6240c4c98a5c9ad717d44818a5d1a8302a4052805d00c235042df4d6985ba34f419e8d5c9acf29144818d0d14b935963c48a649ab71ac43bc4903948a356c48185f51abf03fc2a34cd9877a3362481ca35120629942dc8d5f07a635826b1c6390e3233d26afcd5f01d617d42a34d5f946a240c5328a610f9a16e42bd8a3d068a357c6b0c7911471357e43982e51abb262c45283229ab7356c2dc48ab919622aa6adc5a10b4e29342aa8a409ab319d46abc4410a8934de3488d4314a1333e07f8a3492071e242dcc5f50152029402e8061120616e469985bc920717d469b890316ba2912481cccf14ba240c2d68d149aa702a405189ed011211e423d842f08c534de6a98d369aab2f243db4d538f4a240a6a8cd390f7534de6678a5d14aa34dc52886310d22240c2d68a4d149217d46a487d30b8e353c3db899912f224fc33a84410aa615145224d4f8152029c38b87190eae1bfc52c4ccf9206333c6a4c77f14c9333e6a489030f661e043d480a9014e021c0448c0f199d35263f589029a2733b43db49038bea02a4052805d00c216ec31689030bff1fc451e8a5d0696340c2ff49038bea02a4052805d00c216ec31687f114ba352434785f50152029402e80610b7618b43e58a4914c234dc52880a30af6344c348851f14aa11e43f4844108b6299452285d309f635343cc898b12f2240c2a080eb022d353605480a70dce1ba43aa872b14b135262fa80a9014a017403085bb0c5a352469d4d4b842a1a126a4c5f500ba01842dd8d3714a229842bd80a9014a18b43e5876f12ea26244c38a3d0f3221cc3748a391a8f1e3c52c4d4597d61dba6a1c68f176935063f8862c9a7f0ef41984d379a6e018402e85bd0d662ed269ec3990f3934ee3f88a5c9a732f243b745ff8bfe28c269bc5f50152029402e80610e0e34cc2dc8d358d663092699c7ef0c5934c638380a9014e1fac358875a9a5f28b41af8a309a5b0f0c3dc4d2b8c661942415c82b0105348634e865e981b02a4053868f1819343e6778322924f24a44934cf3819214925c7cb8f0db9336607583229327029405183631a4120463738660901b0e3c3ce45ff868a335c51a80f701ca33622fac8110bea29142ff861b0fca2934403c55314b917fe4c985ff102220342bd8a3d19e6298405388070e5a29646878c8b176b02a40518bb49a1f343c69148078152029c3ac87570dce201c691c68f0ede0d3c691480792ea201c4c387989a1f25d440389871a1e1e62694c6bf0ee5348e3608a2c9a3b296439687569a2b154c52649938bfe29844c98a5d0fb628f2687c6e90d662942684c6a70d6629543188a508bff17d44068089010a169c2d685fe93271f2c60348118bea203404480850c0a167430345f58bea29946848a6110221f4451e48119a1e264c408877714b920466878d15146a17d46848a6114ca20342e0857b1a4620424c9cd0f1a2a17d46848a6114ca17042bd833b1a522974408c0a9014e3474347876f12e625d440888071326261c3db87990e2e1b9c3ab4d1d8152029c68e4b758c622dd2694ca3518a228f45188c550732345a693c79d03a226445ea82fe9a1f17d404480851a1d349605480a30d1e1a5c23d843b14a1348e05280a306760d045188d2181ca047a68acd0d14ba345468fcd031479345e62d879c9a2b34542fa8d0914c2343452e8a650f9a17042bd80a9014e2e843478d171a3b1d6c3ac86e70e2e346e3cc8d1998b61eda68bcd0d0bea342430d87f29a2b17d46848a611a1a297453287cd0b8215ec05480a7011202144b989751022201c4c989870f6e1e6438b86e70eae343e30d8d0e9a2702a40518d118d1e11ea687c5770c0524965f489249a1b02940518d0b81fe0d7408e4d09901a022404285a70b5a180a683c2dd05fd334e2208cd29a0b032466f4d03814a028c19d834519c228d22fac05d00c217ac2fa877f0b7533f6072836699bf108429248f783a22e72406c06100ba203447b85eb0bea16e247bccdf148223dc67e8a4c9a03155452e4cff8152029c3f586a50eb133f62aa8a5d19f71fac6034cf98dce193a67bc0a90146116c355847899eb080c33b48f78c3623dc679cc0714b933c61908cef933222964bc88a499db2664671c979127d23de5328ce3146223dc51e4ce98ec625944088897125e0c0c28c865291ef20342f08a49148213d466f85c10af61f541a588f71022264c3dd83c30f0a28e2671c80d0bc22924520857b14ca13d46718a3519d233ae3ea8a3c99d3339c2e088f71022264c62a8a3c99cf0d1451e48f792e623dc05480a501461dbc347847908f6150c210811719cb032428e4ce3814a028c1aa8ce181fe047266fc80d00c201742df85e10b79335e05280a306760472606c7590eb61ccc3838a550d222942406ca41148a335c051880d014a047440680a5014601744d58c0d0c360d8c08b80e900421dcc05480a3011227b403089ab0d6e) (ReplayFast.packedGroup 6 0x27f629281630a4127e6082833293eb25742a9802493e32a3c5458553152d27b602480470d1914f629e8324930306fc4c049eb86ba2a0a4e5c1d1174526ae1ae8aa893470c44187829503e12656355877893130b7c1a481d105fd260e1df834307f9260614581ee92f3073c5ce49718d2635f24b7c7d7198d25b63e78cc0804b271c012496b938625b24b4c9bf12d525964db896892c7278c4b2495d939e258a4aac9df12b925264f38954925b276c4a4492b936624b2494c9d7125524864e98928922f26bc49049139376245a488c9cb1225242e4d58910918326a448540438062010a01cc9a50071025e01388c08053026c01d8028803b007404b401b8036025a00cc019012d0096504802492db2814012496b940200924b4c9f900492596512802492c72844012495d944200924aaca290049252650e8024925b27d4012492b94320092494ca15004924864f88024922f27f40124913941a0092488c9ed0049242e4f58024811b0234012408b81160092024c0490049011e02380248087010c012403980720092460c9a30049023e0478024808b0114012405b9182016a008c8c1002121ae460886a81072484041480192422002472c92111c920664908818907b248441e482192ba2082401c95d10051ffe4ae87fe911b2574446481792ba205a442c97111091ff64b887fc920f25c44a448f592e2242a42fc97110bd210e4b88842907325c441c481592e22052419c983106523ce4c1895491c7260c4714879930621e242ec98310b920de4c1883691232604448482f930220ba43bc98110ed218e4c08862907f260441f48cf92f2233a42cc97910b123c64c48d8c9107262444148eb9312244a458c989116123364ca88cc904b265441248cb932a2442143c8cb050d22de46588b6899324a426448579252215a05fc929017d23a6494891691a724a448344a192c6128220bc963082d20b64b1882c8377258c0dd476392de1d8a468c96d0ec5233e4b48762919b25943b1489592d61d8a321c92d0c85224e49586428a0b23d4282489191e21412442c8f30a09132647584c8894323a4250441791a2105a441c8cd082d2166467841690af234c20b42ef912a0bba419c89305dd20be44882ee850f2214143482d91060a1a0ddc8590375209642b81ba817f20cc05f4083905e020a410c82d0105016e412805a903f207c02d48039042016a008c8030021200640080108fff1ffc00847fd8ffa00426edc43b0cc535ee3188d7a992700746494b7f807e2dfa5a3c765168d367e3188d9e9917029c6454dab8faa31a2602c639180930360248daa91ef0d946eb47418d2623da270c7e31819113e024874081e700f407942d3813e0b4a168c09f05a1066e04e819a833b02740ce40d38056034a0ecc02d03b1075601681d483af00b40eb40f1807a03c2106c03f0419082e01f820a841f00fc107444980821122226c0410899112e020844e885b0104225442b805e10aa214c02f0851012e017842c805300a402540a181421382068c02b01a133463568cd0992300dc64844638092118a074c03301d10b6e05382da971701245c5422b808e08aa112c04704490426022810883ef00d40fb41a5814a0692114c047045108b6023822c844f011c113443f806e10fa0fac03503e907c601a81f083e700d40f941ef806a07ba6d6c0331bb5123e252848e976336746cd43b7806e0eda4b3c98912ce2ec24bbcdad12ed38163a984cf0eb5380e026847892a3258c4a84e01830215326ffc45b0a9937f6026811e9bf70bfc44dc979113537be2e98ae0929b26244a6482988b611ca40ecdf30e3e020c4148983103a37bc37886ef00b537e621c86669bef13ec56f4df58e021c0c0374827904e020a6f9c5931be30e843ce4def8f361e641d0839f0b22016a6f6c2b1055e0c826f5c3db1bd3173c3dd4de782a20c02411c05b1242208a6f2c1630c4d378e2c08ae08ff31fe40084de185460a841904ddf87023776064830091af260c46b4ddb8186055c0744dd9888211e26ebc04d023937562c087989ba7013423d4dd18f1e09aa6e7c2070c7a19da6e6c7190f6d2d8e2708b630105372e2e087b69b931b0c3bc4dc78b8215126e2c4530a891dee361877a9b8713ec5704dc189e21d626dfc4390cbd30c63858c309b7b086c198493f92f224fc33b4dbb85ca0f4c1bb4db996c21ee46dbc3c3153d36d6110833887df06340c8854687db0fbc04883ec9b670f6c6d8c5dd0f7536be49f8dad92f226643dc4dab87c22e2a6d4c37f0f1e0afc1354da797060bfa6d2c5b70b6a01ba2d9c5b10b6601ba6d1c06b00da0eca6d0c19107e1367e348876f178a19e26cec7890f222b226cdcb0d0f162aea6cccac307122b5a6cbc7dd1a7936561a18d9385ca36461df83209b1f1afc6664d8d92ce1d8a6c5c1df0cc136260c685469827011c6094d8785ae1cec3ac4d85806600dc2924d8385220eca6c0c2df05ba2a726bec1d11afa23da6bfc6310c662c92413c981104d35f65e682fe891f106c2474d7b8cea2f043274d79806600dc2934d77930e29746b8c9030b7235c45268d758b3a35ce2a88a409ae3261c52e8d6f8aa6240a4adc98112b535ae04180f1105a25744224d4185be0bfa1f1c3e30671261e2dc89870b4e290448185a11151261e48189871a8214ac6a9c6bd1aa5359e37487989a83))) (q (q (ReplayFast.packedGroup 6 0x24c444c88f10ca2194c17f830301661bac376840d071a22443fb4eb19d621a3c34b86951d222c6a758c34d05be1dbc4ba8973178e1edc38c8eb10c663ace0e88e489d632c6c757c6a71d213ab62bd857099bf196466f4ea98ede39244ba4cdf95362cdc66f8c0716693a964c1835d1565392649888990ca634141814cdf85be2c8c54081d11c1e0d343b78975126222641818e49019218cc66f86528cb3281460886590b823aa458c8a0f162e27345258a7516022c545478781069a175c2ec8b1316ba3a945884eab8cc23a9c5684ea98cb217046088a051d52171c5398a8d16162c241a68781160e2d7458286950e3218e43b7897b12823562754c6590b8230445028b3513ca289c5318a81166e2c3454d8781069a17142e48b3116ba2cac752c6950ede25d40dd897a9d4318fc74ec50111e106ee4a082df0c7223c4281850116fa19dc38e882b0ffa09740e381ba96fb08040fe8b5a8cb330445028ea513ce299459b8a9b1d423a7459a8a81069a2cac34a876f12ea226416f8a6513ce10ec292865901923694181871316f93a9e0e28bae9aab35543b74ea5982228146138a9914fe2ccc1a68ea116521a543b78973178e1edc38c8b2f1d471bf469a4ea18d3a3a4274fc7b71332338c40486750ede11045aa8e22821b10ec5db845b0a4a043423b4c278d66309a74ec43b0a423694389865e9d371c6431c86751d3311045aa4e978f022b5a74ac1c50cc13a361c18b2714f23a341a58e93975e08e41fe4e9196ba2edc60a84d9031e180a747c29703dd3a365938a79069a1dba745c0ff06653a261c58e87839a0bfa742c243048206a41074e838a0614040938b5a9d0323843fb46598a4614840648659060235f61c087b0940b35f45028c11167139fe58c8aff0a9e2bba73ec8b3122a326c1ba4a059afa30445024e7b901e267a73cca1507a60cfc1018cef1c3d39de35886609ceb0f4c5bc4e7386020ddc1ff8141015e05ac738c12d01a639be41c884a9cdb0f4c1914e318c721c6447889970f6d28166be8e3113e22814733cb351632154c57f4a059c42281457d8a71069a399c4cc88091ce1399e3db878115f21c647368af6940b399c7108e771cde26644048a051ce62c52502c55314ba277c7308639164e10ec35086630cbe1c4414b8a051b4a038c2944e6f9cea23ac44c8e6f1cf2154c5804e79869a2eec3dd83d507ae1edc3ae8553141e292c3c08b130c7e1904369871f0aea20ac09487fc9cef39dc733ce6714e939de16f8e7511e213ec5808553161139d64ba89971cde39ce1a68e718ede1a3c6134e6f8f6e398438c8b271cdb1c1c732c69d184935f67108d7d14ee2a4459182df167a2c7c7328999133e226c452880f15a60f0c1a483831a820ff4118832113561dda732c7bb1c2b0f0c5694d7d9afa3854718cb171666154c57e4e159c4238c457d8aff14e227145218a0715160d3434b8e1503a20b7c4ba8973126222645e3878105fe1eec3db8af9071a0e2c1eb83d50c661c7c731c65116b21bac5b74e3193e2388416f8e311cc6399458689c91416291c5398b0903a20d3434b8e1512ea25cc3c0893111322f1c583865105fe39ae3dd87b70e3e1bac376838d1cd30f5c1ea88809ccb0b7c27d88cd12e6399459a8e15150139967328e678aa629f2732c2df09f623c44cb87bb078623344b98ad91c2b0d3470a4e639c6218cc2a98e618f022cb2718c2df14ea2c0458a84fb069a38543c08975162618cc4784d7d9c4235f457f8a711c622a2a6becd7d161a29cc5468e5997ce2b3a727c0d30ffe20ea717c6a50ee935f627d8d7d15322cdc16f8e53181e2ac47178b289afb13ec7278c0f152618c47298a9b150635f41728e2a9c9f13ec16f8e591502393c47889971cbf394c6be4e5985be396472ecadd1312225c4668631181e2caa72dc6bd0ef9396616f8be71ca635f44cc88cf1caf18c46078ad49cab303c588482d839e0e1416782591059394e1ae87769ca304a45b64e4f8c6639363c08a7a9c9720e440f4e498f022cc2723c95f0e4d39163528b109493292400e801900362442721c42b00222362720c2df11e138fe5768b171c7b153c57e4b8d91962e3464d86dc9c772af455b854f157138e6713812a905b1bb44164e3786ba1dd271acbe7159510b631e842c9ad70f546b54e33908620aa718cbe7159938be3188e2d942a38ae47889969c5321440cd4be7878626245f387ba9c4f21245ac4e259c4a0d3c1a58a669c4b29b41a68a869c47388c1a3834d1505388e533834114d126261c189889c4338847118b010ba62bca711c5c70b962bc2710cb1915fe170c5864c8999122c5270fc2e50641387658a85811611386e2fc85fb0039386626684d508f1385e1df838907f938563b78b3d0d2e29d42a98a709c272ab43748aa89c232c642c08b0c9c1f2c8c34b8a809c1b0afc16181c2843f087c3464e0b8d4e1a0a704c049008a1522703c4d508c532e631c8cb89b6f2c4c2c08b06943b35f450e4d8d87860f4c54f4d7d8f7628546db4b7596ea331e59886e916452dd65988a19164528a66bf8a258dd2193a510cb3116462b741c48ca8943b2ad462a8a9c943318cc3274a1587a61eea508cac115560b941e98374941b2c8c5408b2b16ea2aca300c03500660c422fec601012617f2504c18f021128164ef8a5d00dd280658785811605) (ReplayFast.packedGroup 6 0x3bb653089e30e322ca46188eeb8d3a1982735cb3313c2297c51186971cd63ba63c68b2e821b1dbc34786970d2a154c5908b29021a2bf2773c34d14be288c1e18e5518321ee43dd8afd098e17042e78ee70ede1a545ae8b289dcf25d44bf88991162203c4764ee58c661bac36e4e638c661c8473148ed85be0f0c1c188ec913f074434b889f1a813b7e0e886569dbb2664757c89b1ce70c04730c0c90a452dce0dd878314fe2cdc5b985c10b962bf43b9854701d639843588b209cc31ddc6e58adb05be0f0c4c4889716ce0c8c1ae8ab096e72dcc72c4dcb867e372a72ac99f101e265c458899911360b7c1e183831ce5372e7298ab096e73abc53f4a0585562fea476c30106ee0ff41ff80af02820b340698839105519660578e70896f169c29141bb8cb206ec5448a8f180e155454b428791da02820ddc659140a12dc5718b19162e29d45808e55162a0d3476e8b0f0376225c5ea8bc712fe1dbc34786951622305476f87171b9506ee5718a7516023b74587834d09ea292c4e68a0f16320b7c73082870b82175c2ec8b73060607143c08b131dbe1dbc4ba897b11f206ec28e8b1108421a843314b73960217045718a751dba2c3c1a684f51496273450782df019a3b944cc8edf0ede25d44788ec70bb2175c7508b729dbf3b7c53a4ee594ea20243b78edf8d1e1a54588845b182a1c1c39b86890a9619840de80ff04492dce32087f91dbe2d62143cae3160229d476e8b0f1cc20d3427a8b1905be0a1c18181c50f022c4c7188b110d3a198c60a84210e2e2dcc28e428795c62c0453a8edd161e398458c82871dc71eec770c3c315a10a1e57180cd019e2c0427a8a4b139a283c16f8999132e233c475856f0ada049c1438ec69cc329d416f8e609dbf0f5439087b89cc315ec1a685171cc13b761a684f505be1a5c3b7897511e218c43198b1116263b6e22d86a71db31cac3414e558cb212dc5718b0109ea395476bcc11161d3b5645b899e9cab29d416f8ed5112e23343188e549dab26245684e6186020e04448c7070f6112de32c84b715de2c3444885551669224657784f51502224472ecc111645224616f8e5c896f19645028891096e39842e38ed38aaa2b82768c34d1d130b7c7444e618aaa3982767c3030a271d7428986529cc322441a68aed1c6a25cc5e387bb07862b2a71ac76f0d1e1a5c34a8ae515ce116c60a87070e6e1a2433081bd16aa089225bce3515da2c2c59985c7096e1eec72fc3c315b512de2e3857d09ea278451182df1332265c4ce88cf11d6249c2b6856f024a04a409384b71cb330445904e359c6a39642e38b091d92171c2e082df0eee151c19d835d01d62a945678d8d06462f8e5f189889cb31eec1e18e5f15b138d64cb88eb13320b7c71a8aeb13ba287c52d8b0909ea15f42e388cf0ade15b409282cb8252049c7308287882a265c475899f1936190423f84830d9a1fe43fa87f716b20e2c0e682cb050d12de20a8be70c6618dc3fc801110a2239c0cd8617092612dc2444e359c6a171c7648999113626245674e359c6a3964764cc111605395e27b84f90fe938d671a8e571d9e39e63b98e531d9239e454f4ecf933e203c4cb88eb1162266444d82df07860e0c1a483771a820c041ff837507fa2ee40928129038e073404e82cd04c221fc43d883d1046034c2bf84f50ada233c20a87fd1d9b1e0450d4e579cae0b7c3b98acb09ea38c4764cad30d3e2b5272bc99f101e2664452889b05be0f0c1c1834907fa350411883210ee61ddc35889aa9c6b2f9c71a82df1cae3b22765c68f0ee53b264cb88f109ea39263c08ae89c6b265c16f863311e213d471a489194de224466fc55514f922465398a6f0afa13d453685c713de26b416f852b07860e0c3dd8999132e229446788b111d60ddc1ba856d0252049c0dc84150ff221043bb80f306760d741918a688cb319644488b1714ea2c3c54781d105be337c58a834d0d2e1dbc4ba8781162618cc7244cdf8eee1dcc66f8ec78f022c4a66fc68f06760b7c53a81d10c6639244cb8cdf15a13b162e08e4581d6151a66fcb1907861ee438c8e449123196466f889115222a342e38a67180e2a5c34b8eb79aa22a1a726c5030ff935461e1834f1aa1224666f865911223adc7264ec383a218c43a08c390ca62d6424e8b6e9d83226418180c911d6148c724857b0eba15ba75fc6f900b6256275bceb716423af63c08b1c9d7708c470f4eb79d6e171c5858781160d3ade5f38adb17ce3a5a726c8911c9a29fa74fc26110fa20ea448ccdf0cb228144488a7714e63a7c347877314fa1a447488a789d3f171c74f8a7d0eee3adc6078a789d6f0cec31982df0e321edc4cc88a519c619d4220854901d639b41ae8a689d3f171c3198e9f14f23adc75cc0ff176d3ade7118a690ede2f2450a4e9f8b8e1c6474f489199be19644488a049d5f2f9c56d4e6b83a218cc1a6876f12ea25cc4988899178e19447358d4091230b7c4488eaf0b82171c5818b090c6607443b985450eee1a3c220833b1c9224f46618eb1981e2c12757c8911d621a3c3b98b1f0d263aba758c8911d62265c3db8719180e3abe7578b269d6b294c50b88809d6322447588be71d6a0cec3bb8ad89d6b074431982df1c913ac658f87771d62303c58d4eb19cf226aa448c2df0a0e14ac1a68eb10b8e2c0c4e48a470c66074434b876f12ea)) (q (ReplayFast.packedGroup 6 0xf541eb82df071e1734307882110622d6441d88d91de6034c377800d016602bc02588cf06f61b64250444d87aa0f5c16f838f101a37cc3cd857b0b2221ac282889b10122ee46a08e890602272c0e38b6f1046200c06488db1076182c30984c901a6003405988cf000a11345ac44c98a462baa226cba10aa61a542268893103a1b343db84c9133921ae1c78a5b147e227c5a28a4e8a0b141479e886b0aa6277279ec553143d21ae4cc896d0e2e172c295880d0b2215ec1c7879b1be60f0c1ea83d71672154c5a28b1f03a2272c37a889d16de202c409888916b200a41698c39048608ec593868f18cd20660e38b6c8a0b0f0c4de89ff0a09190e21a85208a0b2664459880d0b220e3c3cd8df307aa0f5c2ad82df0a0a182c3db881d0c860dec13c882310fe255c13086f703722fcc4e546438f6e0f0c1ea83d307ae0b7c1c78885113a225c40588cd1e7e073437a827f1e9204b4005800d1e9630e44498643103221ac1078f3c9e97020c4158893102a19c479e4f499096213440a8867104230e479e81b5041d3cfe5b78823100621944448b5912ae213461c812d05a61bdc00581d10c8e083c11e488585be3a241808803015e21340964505933222cc4068591071e1e6c6f983d507ae0b7c30587b7103a22141bd82791046200c43f82610016003c282488587aa0f4c1eb80bd025a212c426881510ce22144108803001e30e40e68e8904fe083c44e880b1e7b00a411d4b7383762dcc58c8a811927324c66fc34915b9324e2c7880d1316226c2aa89cb1cba2cd25b9c1bb16e6337c53a8c931e7a3d1416f838f1e7e1eec4cc899711362fa4180851710193cfe16f838f02ee0ddc459889b1daf272c76b4f3d992629d42ad8f3f1e8a292c4e682df071e3d1c79e87b89e8f0b7c1c7872505562c441ba86a5116622dc44d89911a82272c3cd81c510222c3a79fca7514962734507855b1e7e3d161a48ad09e870b7c4c589851136233c457837706ea06e436a826100aa07340968f41819a0c1279fc2df071e3cdc5fe8f3d9332265c44d8be911623914744880d06ee165479988470fed3cde16f838f1042209c4268f37101a1e6c2ca85970fee2ef67448279177a225a79bc2df1316261444d88af1e660dda649ca7505be0e3c58a834d192625d44b98be911622f1c3cd83750f721b2c3c68b1299272c5453a8a4d139e141c5d08b390d1e1a545888bb718e23ae460a80fd01f2324c39b801b0089337e2ad82df071e163c406898b130a226c4578bc706ee0dd43dc87bb18320aac2e085cf0b9a337c79b8a2b13de20844268c611e653cde4c5855b071e3cdc79dc33f06923ce654f8d5f15993cde155889b05be350474483011e66071c286884d119e21f479ac6d504c13c36067830499bf17342e785c119be163c406898b1136141c2ad838f1672155450f8a5b16b22124799833f1e193cce16f8e45060203340964b7383762dcc798ce531b192dce5b98cdf14e92dce1ea83d307ae141c2ad8b73141e27345258aa7162a0d347858ba116721a5475c8b109e170d3416f838f12ea25cc5f48899116220343cd8ed11a823914180849f038e033428887f7103e1ff4466884710ee18fc096826106f52dce1e18f0a837706ec5b98f2f8f062a62796c6331529343e0758d0e9e5715545474f298d4e30523fdcf27119a194c17587fa9e4f18dc31a87f896e706ec5b98f258f062c5a791c71916253c861a4838307860b7c44b8899115e2f1c462837706ea1ee43dd83ff02ee0aac2638f178282372e413884f03392dce5b98f171b962cda78fc4f709f21fe272cc1c104d135ae1eb8d6a9b9729fc72c834d1b962cca72cca7f05be15545998adb07863c744c48e589e3b225c44c8bc718321eec57e85c10a8e3c6c07f8ab09e37228c4cb83231d8a1eea78cc86f04793c5e3c181ba9e2b13cc57f4f1395ba0efc5594f118136027c1214f0f854a0abc11e4e33864637b471980f29e1b357c5574f099e123c2e2aa8ad89e13266444d8e891c8a0b7c5dc899f101e265c45883c307063bd41fe837706ea350418082cd035603342aa812d143e212c42687fd10fa3be41304f07946a3c166868a449a6334c45284f038c220ffa5d2c12d174a0982780c63315f13bfe7298a9e9dfb303c4eb4efb8e0e274a77cc4f70c7e233a77bc8b906013bd61c1819707fd3bbe057812d109a22341684e8f89e6233a722c2df071a033c1804e27933e203c4cb88b11332226c16f83c307060ddc1ba830107fa02bc096829f1c4d2dce0dd8b730f06391459b4e6b803a00640234e459cd62bb453f8b330b9617041a6810d12e62d9c16f8e8f0f6a3912774c30102860dda722ce4515f93b9e6af8afc9c8b29fc599834d1abe2ac472283229d1f2bf453f8b3315da0d340868973178e2d846af8ab09cd72bb453f8b33069a04344b98bc70f6e1c5c7358b211dce1a3c34a8b2908761a14331865f037a3a3a773caed14fe0d340868973178e1eec1ea83d70f6e25d444c8ed112f6202c2ad8ee71dd23bba779c84910f209841bd80af02593bbe50a8eef15613ba653f81c51dd21c5c52f8a230e321c7c59488270d3a221c34282d303f208f2777ceef0f6d3bc637e8eea9ddf2bb47778eed165e3bc437e86649de310ec5764eed8e2e278c38c8eed1652037434e86850cc6088421a80469ddf2bb429185a91dd2) (ReplayFast.packedGroup 6 0x35ac3fc88dd085a15026f1c58f1bc5066e02581bb033629d453989e91cf30f0c536419b80960b7c0dd838f03362c047708e79112e2f544578bc713220ddc3dd855f101939e67708ed716020b7c1c78b151d9239e44068f6b112e22bc7794e79931626144048bc717421ee43dd868f0d2a1c5c73c8e209e9b25d44b988b11de72f1c1bb855f0f753b2658a8ae30b0e20344c5898510122f1c59c8ba10f721a3c34a87171cf330545884b738d1e3092282c68f1bb5066e02581bb03363ba44f489c91416291c779850516122dcc44b8bd5178e26447a687ba96e727a44e58ec88a0b2e842a9868f0d2a2bc47488b0483370f0c0cd8bd5132220342c08ace8337066c1e18b730b8e272c73c419b87a6066c16f838f16e61604406898b1136202418089cb01923db42824f6f82be047a7b6cba10aa61a546328f3795522bd475c8b1a96e70f0c567419b85be0e3c0cd89e91392282c5238ae10b1e20344c288af178e0dd43dc87bb17fa0aac2e78f3693d316042e3880d089b316c3dd419b87862dcc56583c307aa0f4c1eb82df071e163c406898b130a263c44d88cb178e249c5dc8d411c8a3a2418089cb038e033422685c709ea1edc2b688cf09821b4c20a819b09271224473805b13d200420cdc0530926185c0cd884f104e27dc5098f4f86ba356a226c0cd0b1e20344c288af131a25441e18a0b148e113473c4b7396e62b8457585810b8e20344c5898510122f1c5d087b716721a3c34a8717182a2b9a5b9c3d507ae0b7c1c7858f101a15544c589851612277450f8a5b1136232c5e385c709ea350418087b70ada233c0e380cd098210545ad404b80962a0466f8b7300962a0453189e51632156c16f81bb071e3d3c7748e73166a3db444b8bd516ce22bc4c8837706ea20343cd82790b22200c42681730646394c559417382e602d40964f6d95de39cc59a8ee905be0e3c1808f6b1316261445288af06ee02bc0698e53106a2acc423832302e604b27b5c38f05be3d8618080c91eba20327afc89f16460b7c7af4f5d8af6148a7a7cb73009606ec5408e73166a394c7894f458c621a4c3294e7395de0b7c1c7889f16463d841c7889f16463d3c5774bfb85be39ca025cb730ab606ec0258a751dc23d145deca4b139a283c16f838f1eba2c545de898b130a226c4578bc706020ddc3dc87bb17fa050c0578f4702ee2fea7b4c84902592ef616f838f101a1e6c24f8bbd1ec6051c0a883771ecf0c047b2c89b11653d8e2cc880312353d7657182df071e227c5878f5d1ec3262c44d8f5f860203246324f5d95c60e3c44f8b0f1e9f203479fc57b1689012e5b9855b0376012c79f8f4f067638947a94f5b8036245a7a9c77714f93d3e4d68a2b05be0e3c7748f4f0f7626644cb889b17d222c46a08301101a0ddc1ba8275035602bc2c8881f1046200c42f887f109a075c0968ca900fa09827a7cee913de28ac16f838f0b9e17347a7898b130a226c4578bc706020ddc1ba87b9015e281279fc2df071e3cfc7a9833b067e0d347aa87bb1332265c44d88b106ee0dd45f482df071e20346f9879b0af6164413c877713ba296c40f8839168a2c7c0e883051eb302bc0694f57803625527aac77708fb11f45574f539e7e156c16f838f1dd23d4c76ec2df071e20342bd8f4f1dba1eea774c2df071e3ba27a9c98b130a226c4578bc706020ddc3dd80af0b9e39c27a8c83901a53d3e305880c9e7f3cfc1a48aca9e7f0b7c1c78f3f15423d24774cdf31316261444d88af1dd13d2651f89c10ab60b7c1c78f490f7626644cb889b114a2fa44588323101a0ddc0b9859111093d265018a3f1382156c16f85cb1e9a2b7c5f48f1a9e7f156c79f8c191e913d362e685cf05be0e3c406879b0b222ef45b7882316b2255c7a687b91332265c44d88b1110a0dda7a6c2df071e1c8415583750dee22cc44d89ca977b0b7c5de4f4b9c96034a7a4c3170ab6032c2e087bb1e7f39545654ef385be0e3c4ba897317d222644588bc7101a37cc1bb87bb0b22173c442404b8786012c5364e298b82172c6af8a708c27154c7458a7080972dcc0dd804b06761ddc0dd8b730c26012a5b1c6b30cc5184e1e1861290d71e345964613869a2b62307c719164d1326730830488fb17042e58d5f15f5012e798804a889b0f541eb82df071e17343da882b16b21ff45b78ef308fa1bbc31f86da88271b3c13040cb9542357c56f404b87a611344c588090096296c5198ba10aa61a545218eb914a5012e1c782df089a262c44d8301019235040e381c513963a245dc898f124e26145e388af131a254440483d507a60f5c2ad860f1742154c025869500ae04fc2c980cb0292050c1bd84c90826185c25c8b62882720245d0868f0aa617042e687b5010620ac43f87fd04c218fc46784130db61b9c309886b1abe2bd4449c43b0ccd21ae51a89b717322aa2309caa11abe2ce2307caeb0a0b319458f44df81fe046a025c98b10120f4c5d085530d2a012c264c9f7140e3ae450b404b871e262c44d8d41038e272c16f83011d122ee44c78927130a2f1c457898d07aa0f5c02585910c1622145b787f70f6e0dec5ac88770e3e0982025c3c307aa0f5c0258b6f10a22d640cd85cd094312e430b404b87860f541eb82df071e012c3db84a109be1c7c30b8ef31c5112864108b5910763bcc06980b3015e233c36a837a8097)))) (q (q (ReplayFast.packedGroup 6 0xd2472a8ee90f7630647a485c101953c2601e803f140e0ca46af89f69d130b7c4c288af06ea0aac1bb898b11363a24041882116b221fc4268f4309f23c7c09681c71e193b8e610880c9dc328cc6af8a429dbb3084180465983760e3c04082df0a0e3b842e085c70b9e172c79c8f3b1dd23b744c58985113622bc180865906ed3b86283838f05be3aac4f487bb1332265c770889b17d220342bd8edd0a460cec064830503a21de43588ad29d57363474fc35d1d271af43bc4e89805600b41824e7598a6150271ac5811019389e4cc899711362fa47b042cb8d3e1de20ddc1bb009602043f58a7e8377020416f804b03761fac5118a5f15da2b6c1e18383069238d42e385cf0b9a172c57e8f1d059639145588e2716c23c6c4588a049c6b0d241e1838317ce1eec5908999133e1ac444d88a5101e35041fe82311c3e379e55888ed86ba1de20ddc2df0a0e06ec6f38a2313c22c2c2e38adb07860e0c1a487bb1332265c4cf889b1162203c6a083011d120dd41bb83fd038e049409482cd11d9379e04087eb009523b6069883510ee1fd475082608bfb0f0c3dd41bb8a0e156c0dd87830bfa3b8456d45fd94be288c28382df0f7630645fe85c10b9e2bf42a380eb1abe2ac419f83231e363c745b388b1118623b456d42cb8b82172c77341bb809602041e187eb15b5020602580810f2a1fca086c6fd0cbd020673a8999113620240408b1714ea2c541a6876f0d1e1a5c58787071d55020673a8081021a29f40b980811cea04345758a5b143e27745998a7d132e23ac4cc889b05be39140dd8de7161213d42be88f10ada0b2c2b741bb9cea02040868aeb14fa156c784410d821a1554576410d933220240dd834d0aaa38d459c40819cea141c04085c70bfa3b8c53e40819cea04342fe8a7d16662c247498b2702e6296c50f8507133e203c4cb88b11332338c44d82df1d122b641e183831dea23b41bb837507fa35041808081024a04a40e382390462034c65c8e9e9d2729f44cc889b15b20e0c1a48be71a822c7c0e28e8d8d3a1c1c3304c598b063dd241ecb2d0c662c7a2fec10d1cea266440485fd14fe0d343b785530d1e1a5457e8e91165117f673a810d0a0e17f4539899f101e265c458899911360b7c5368e2507860e0c5d7837706ea0ff4180827b024a04a414f82d101a620f444745fd9cea2664404899f101e226c1a6876f0aa61a3c34b86950bfa31647498aab07a63a3456a4e938d1e3a4262cc04b062e31622fec34d0bfa2b3479c83831d25316679b843b18b1043673a899910121e0c53f8b33069a0432771cad91dc30d2472a4e759cea29d458a834d1dc617047928e211abe2a9c7708b5d1ea62c427bac1250add3a5e2b784970ae939d673a87bb07863a5c56c4f5581e2150274bc04b1d2e1fca761c6951d85398e38f8e629ddb032418181c503a23bb45904e979cea3d543db87bb0786285454f87830bfa3ae456a87191d2d3db6111868c9eab39d43dd85531e7139d673a8c89166539d62e585c11cea29fc57e834d1abe2d745588b2907a63d4e34a82030ede2da470f4e758b8e39d43c18a729ceb17041a68e750ede1a543c18e2116ba2c1279cc3c31e7139d62e082df12e62d9c3c18e211abe2d745528e75160935ae16f8d6a9cc7074434b8e629e730f4c79c4ef38d423052770c3d31cdb357c5534a0585be0c041bb8375019a05dc5024de78b8e2b842aa8b089ad70e346f3442d893e2dba20ac1c7060506ee2aa8a6e82e70d2456c404b8376012c54d8173151e2a342c08ef3151e2a342e3819a82e7012c0dd8a9b151e156c20a842d1332265c4528be911623b847298a8305ca0f4c0b984bb87221e6c13c837482e70f4c2c98591145e26c43fb88470eee0b9419d8323150e05cc25d4c6d87ae0f545ac442d809606ec54d8415151e3d4c2164c618dea25e2309c2e51cd910b65478e5315060f4c50a8b6118da17043098a8b17d231846b54415809606ec54d842d15123d544cc899710122fa420a857b151e2a5c7b68a671d6e1a5c7b84f6d94ce17042e58a8b1eea1a547b64f758b962a2c2e08ba11abe388a7aac04b03763d5454d4f7386ea0de4176812c9edb2d745494f55952e2a3c7aa8be91eda066a7b8cb4515213db62e085cb1516357c5418e2305ca0f4c78d4f55951e10547a9c60b0337066c3dd4ed78d1e1a5c6128a90885b10b45478a671dae2a0c1a18a868c271e743cc83910726184a76bc58f03363b5c779c9971dc32fa420a4ed798321eec5458ec98b82357a216ca8f033610b44c28be9178e30643dd8a8b0b8235ae6af8a8319270b9478d442d885a2a3a495ca310032007400d892a8c272a3c2e685cf145e27cc4d8861316b22dbc37785048c271c84282c78d152910b62c7841590e62a1a0cdc3c3150d012e0dd804b03362a0466f8a81071e3844406841515de262c404889b1a82272c0e28b23085a304459a442d8a0a1dba20acc931631066e02581bb03360cec20a8a7514e627a41de83d314d23d4c53a833b0c2510560cd804b03760cfc1a684151ad627a42168b08882b066c1a6833f082a35ae5538e53162910560cd833b0eee1052216ce53154910560cd833b067e0d340dd804b1eaa0f541eb83bd05be2c2470e89dd143e296c557880d1316261462988cb178e1edc7458afb09f6233c2b6856f098210540948b591056) (q (ReplayFast.packedGroup 6 0xdbc4ba876f0aa21a5474b436f8fde1c1c3d8857b0f020dbc1c5838d07860b7c44c88eb17723ab427a85d70ae628ec4ff8e4915ad3ab62d08ace8f570d343d5876f0aa21a541e18e979b1a39e65668eb915a91eae3f7836f07160e341e182df12ea25cc44c88eb178e2ee43db87ab0af616845678c2389ea15ba3d5c7b10f061e043838b03163a284c52784f50e3e3a5c734441587862b641e1804b082a2b2c2e0834d0f56227c4f18c230ede1a547bb8b290ba62d7457e4c2387a62ac42e0834d05be25d444c830101923c3458585d31dcd278e3f785ad18fd1eae1e187aa9123194424e86528f570e042e08adb0fde16b476b8eb70bea18a461187b0882b0d3416f804b082a297c51f87ef0b5a1e0c52389e3113e293c3d5889093c70d3416f838106de1ec43838a4f03a21a5c760890f92ea1dba20ac3c300961054565834d07860b7c025890f15b61eae3f785ad1dae17d43d58eaf0a46266406481610f6e0c0438b8bd512fe1dbc34787530ea20a44277806e921f0f0c56d85ad1cf110561a683c305be0e044ff890f082a20243b786950d2e2b2c7bd855b1d5a16b42d785b913c62ca45908c311cc93ab67af8e798fde3b5c2fa87b11812398e07185229c9311fc734490f869a27844e08bb90fde16b45ea87b112fe1c1c3b7869713a110564cc87b7122a0dbc1c5838d07020d341e183d507ae182456584150ede1a5c7bd8ead1cd220c474b890f09f6155a20ac3c3159626643db891506de0e2c1c6834d05be25d444c8e491cc631b473488371d2e140c28080d3082a1fe2731c34d0e3e13042b8857b1cf23af2724c975113224c41e983c307022b2c4cc87b707160e341a683d705be39247a38ec31cc63d247bc8eed15613b0e1ea83d7106225843db838b071a0e043938ec31ecd39263db871f05be39244ba8899069a3d1c75e81d11eea0c0a756c71f09823ab475ecf5f168a3af27b3cf671ef73d1c7bd4e499c922bb27bdcf771ef31fbc3d887830e0e2c0a7bbcb0b0a0a2c827bac0c91e913d9e576878315c13d8610782d304793d7e5a28b209e93148c7a3c5ad0b3a2c2a7a1cf4106e92e0e5c183009e8306ac13a82609e7706bc0eb41bb83762d6279cc1471ec520460e288109e6f18ec4674f338a2e0c02792c985119615b2790c8b713213c76094812501a53c362ce85229247248c2ef4f098bda17a47354ee9926a2252770c03b007e284c0e8823e97df1c445f74ebb9e22074452745f58bea3aea76bc033006e270c2d685288beb029405485f50c5d02fe27a82df019a04a405f4ebb814a02a43164eb78b5a148a755c0290487090c11f82a105a53a962ba856d025204942c28b6c9d130b7c1c68f0c9cf3074473083029cdb39ec3dd4173869a05ca442cad516ba2b32282c59d1689012e4428a9b151e012c73c85c10b8e172c5468a8b150e0f0c73687b90a8a116c2824e79950e0f0c5478e6d0f75141654987190a0939ce30a83fe9cdb2a1c4cb8be910e61604546858f151215ec1c48b45152232a42824e558b2638a61c9879c9c4f0a9415782409bb70a0c3cd47af87221e6a025c88500962a643f587ae99bf0bb41bb47af910a2a645478a970f5e15545444b738406387a4f4c63d03fa19da3d7c885152e299c3d78a910d2e221454d8a8f14ce2a1c6a885c70f062a323d7c8851536299c0258a97151e2d142d387af151a3b5c2e38eb6910b0204540888519be27a2492c9250c2d27a654089e91646272c5ea8991101a28843c68e1093d32a045b98b35071e299458c89e713d22f544c8880d0f3615ec2c786e715de148c29080d901c610d421e894900de078c73b49e995022dcc59a838f16322e8c6ed8aef0b1e20344c58991114a203c6ad835d13d22b726edca8116e62cd45d1838f05be0c040648add0d623d744068779131626441ae88a5101e27a655989e9077e3aea6e5cb6f032e0b345ac4bbd8d6e376a5b9cb19069a155473948858102012c59b87eb110927a65408ea51ab522160408b19166a22142aa8aee910b02045408b35069a2cdc56e8383113e2c8c38389e912ea226444249e996e61dba442ca81166a0d3456e83831ebd104e0648526819702b4079408185be012c04080cb141e27345258a750fd62c5c1c78ad107860d242098ae3110a1eec5fe87b91e8e27a44c589851322226c457880f1c8a0ddc1ff81771b9527a65258349071e283c3cd86e71e4226245d18b0f038a39da442c349071e0b7c4cc8997133e226c5f488b1101e3914406837707fe161c2ca816b1109104e1a483c3071e141c20985c1177a156c710854713d203ac6b48e6c88270d241e1838f05be389c3dd41b98372104a4f4c2df0af6157c291837701923d9a306c89b060106ee0e88f411e4d032e16f81bb071e032c51589ef0c1a29bc2c7880d1316261444d88af178e39e44f4837706ea1eec60c8bfd0f7205dc15585c114e22d644248f3314da0cf432ccd5f14d1183606581bb071e020416f865913d229b472a87bb18321704538854701d638a4534833d064635a45b3860d11860ffa72aca6d14e6141c1c789971caa2fa419d87790d6229dc654878d14f5260e5f488a28cb339e4065c1bb071e020416f86591d5627a4065858f101a262c4c28991114a22bc5e3880f06ee1eec60c8bfd0f7205dc2e08f091d12027c51d89831dc1032e4f48acb15c2) (ReplayFast.packedGroup 6 0x26dc19e831f9f5a0ffa0ffc06700c6069400b80150026258c4ed8067139e00cc0188017002a004c7d1811701d607fc7d7895483ff26fc1cc8067139e1f744db8017002a004c6c283651386245c2c78d9705ba0cf44c589911136229440782ff196a0c7a033c9bf002e005400987e712c6019c3e587db03fd019e4dd89e700ce276e4df8fe3136d019e4db82dd137e0cf40098015002e1f9c4b1839900ce00944dd89e717b603ac1918d69114615ec44c8d791e66270a4ddc9bf0026005400b87e712c60e6403389b705ba0cf44d489a5006600c41e487d113760c8c0758117032a0ffc46388c311362f1c18087b917fa0f6c0568e3293771f441cc89a9134a009c45188a517d222644638999171234f417f83fb07fe1eec3dc8bfd0506127c0a682a502e222023f3c9b705ba26fc19e803300621dfc4f383c90fce17044dd87cb0c423154687811693771dfc4f38013002e005403380250fce17844888ed709ea17044df89b707920b7419e89a9134a009c3c287811376276c1c18efb1e36226445888eb1d4223c46a083750c8209d436c8ea49df71f540ff47e7937e26dc76b8013002e0054033802505ba0cf43c287810f06151c4dd89db122203ac27a8f8b0c6600dc01a8efa83ff301c4ef40679fe6019c4f381bb8fce301a033c067002e00540098ff30a563f9c1b289171b0a270c27989b705ba26fc19e83c903fe258c3e88efd0f722ff46d981bb1f3a0c820ddc9a9134a2d6447987d10732009c4518be9113223c45c4879d05fe1b1c0dd82830b2a1bda7cec017002a004c2958fe706ca245c4db820303f626a44d289bf0fa20f2477e8bfd1b66020c4af8b590f720e6416e833d006600c401383231fde03b408b87f9032a0ffc4638ef90e4d3bf61cc83c905ba0cf44cc899f0fdb226c452880f05fe0c8411883fa889b1f442c385d3089a34f20ffc9bf136e0f2400b801500263fcc2958fe706ca245c6c289c309e60b7419e80350fda303c49482030642228c47886311f3a274a033c017002a004c7f9852b1fce0d9448b89b705ba26fc19e83c5059a07fc19088a5118e019c4f383fb12c61fb477e8ff58f06244277ec013002a005c4df89b7067a0f142958fe706ca245c16e81ff064222944cc85d30f7e1c9477e43fb87321f441fe4067936e26fc1e2833d05ba005c00a80131fe614ac7f38365122e07fc19088a5118e0b346c28063006600c403387e707f6045c50486290efe1e242de43fb802e0054009819507f60e647e04ff39b0a270c00b8015002615444aa4819839a2062650c33d077e32827f8c88705a13fbe4db82dd137e0cf400b8015002603ac1918fed877e0f244898feb8f16279a7f4c03700621b047d44fe7806600c4009811b023e060408446ad8d5a1de27f2c7bb17fa248a7f1c013002e00541df8fe18f16244a7efc1950c513f7676e879a9fb71c7c4134fd9806e00d434786629faf13042ba43db87b60c8c7eac17b0f753f4e3798edf1fa3126c3cc4fcf815e04aa7d8cfb1139d3f3635a86629f971e144b14fc9806e00c43478fa89f8f005400980171f4d3f163c0892c9f87102c2434fc18efe258a45ec803117a0e8a7dfc76f119a25ca7dec60113653bd61e08ef49f770f5c6f44fb98806052c1fe4efb93a63bec3324fb78e2e1ef27dac1d3072a0bfa7d9c3d91bda1ee27d8c017002a004c2bd858f1af225aa7d7c5551f4d3eb60ca80eb006600c408b4fab87920c827d4c4f108f5332e34b81d119961dba7d3cd8512d53e9634186890e6e08927d1c063006600c408f811b01fa06927d0c6350c6e1fd226fc0330062137a7cfc11f023606040d24f9d9df639da7cdc0cf1f33109c2128b6c9f2f23344c24f95830a06927c9c6f507361e82695c1d31a553e461b18f8f81ca0c3a7c6c445088e2d6a1d8c3af076201ba7c5c3bf06463e2645587629f0f1bf43a84f8589e211e2231c41908c53e0e38b87529f0307445404f7f854e06c412f4f7d83d619827bdc399069207447bc4d5d87920b746ae8b889ef324cc44d86511eef1d7c17f4f75892a10a27b5cee90c9d2576526801b003225727b3c39f0dea1e6a7b0c63705c223c27afc35706613d260208b6f1e63130c0be8b589e170c8c156832497ef148c292816517ed3bb635d8ee7809a11da761c6970edd3b062e086249d5b006c00e80448f57175c61c436f9d5a0f0c56c834d06de0f0c1ea83d71b1a3b042c3880d131620243d54ec1937a27fc51d834d1e161eae3d58ba0913f0d3444f4ebd8e561a12756c36f071e0f0c0258173137e28f456c8acb113e2b4c359843b168a15ec2d7880d1862262c333889b038a2e8a74bcbe911323daa724c78d091e15e21b7c04b1c920dba73cc4210a4139263f88f3090cb2f347a247fb887a3482289c5d70f6d1056210841286df0f0c025841515b20f0c1b78adb069a0e0444f83c315a61c1c16f834d07020f0c3c187811b1a2b3c56b84f50a250dbe1a683c306de227c56d8ad30fde0b7c1a683c30e0e1e043d88ead09ea363456b85138a2625d43b787ab8aa21a5473c4513913223c417f8639038a3bac56a436f87862b6c1e983d507860e2c1b7834d05be19140e886970ede25d44bd8973126222644058bb906063b8406685130ff623c443288890c6e18c47b0436f87a61eac2e0836f15521e0c58185d31abe2bd21b7c34d0786))) (q (q (ReplayFast.packedGroup 6 0x28f43d98089010a029405486270c0e25d444c893119d6029c051834b1f7a298425b852101920364210842f121635cc0e281d1145a1abc10a824e9ae7194c3af83029acb02940518087010a02243b7833b0aa2290408f80e512560d2c51e45ff9aca17fc6b94d659aca35d42dc4d6592e62f1c67587b3147a14ac05480a5010a022431385c10c0e35943dd446388f2118c23d4fbd92ea2fa451e87b3015202940428089073234f4654857b14b2189c3c686068bff33ac348876f0aa629342ff85f48a7b1d8429e4f09901e0ff2781c3351af20cca72dc311061a058472d4ead861a0e9e1d383a900dd39ae188830d0cc2198c0b084af1cb70a640374e4d91d2267271cc4b102ca01ba700c5011c9925962bc879102fe055409d482989e21a9c51a845b1052396c7358e3912ca10fc1db84af1d5a3b5c6c885ed1c02189a76bc7350bd2136a756c7370d171a2c15a875492cb28d4353845b1c7239ac5db8b5d031e17a46c88c9712ca03042914e6b9cb628d4353845b09e220a471c84ad192216bc5db8b5d00de063c30d85e91b220b546474e5b8d4e116c7798c710e6e36442f680fd0a9538e601186830a8a1a2439b89de9c1315d42b68175028e38e26fac93311363ddc3294da78d52369610c86849b2328d400d8019003a25926c2cd850c161e726c2c991101e3c0a64ac7b917fa199c1528b589863302456d87d5166d30263e687db15b92fde56d8ac71b222ac25f7c02f005a195a5ccc05b12b21bda5b9c64b1eed27b616e833d0641279e57b8b7315710ec61c084048027004c1d849df80263c224ebc0131d59274e0098bee939f004c5fb49c3802639aa046c0130119022e009808a808b004c022408f8026023a023c013008d26fe0098e088093004c02449b3802627b24d7c0131b491e860098c308b67004c2d9461f802637d226fc01319290f8e0098c0884d3004c5cc406f802601ba0e4c5d30f6d018e252848c806f0a2c134403586820b746d3876e80670e643d0403184023c3c33b4027839e07245b640178026011c02282dd05be25941f18912802b072c17083028027009c00b80150026396c4aa8ed7137d009e031802713660d547de8027804e00c44ef8d851386279c4e789bf06923fa44d74031802e0054009834b12d1009e0318037006600c400b801500263f1c72d89550aaa15444e7802501fe045c01389d708b6152c30f8474804f00d44e98017002a004c72d89551f8e018c2a8802509be0d6448b869703a226fc3b789751262009c28c8f449cb73f1c4f38e5b139d279e0318017002a004c2a7802506ba279a72dcfc50fe2396a7e2c35d00c53f0635f8ba89dc73b8c5d14fb18ba635427d7c6a918350e561ca81d3060d009e01a89d303a224c444c87411e8a0c1c1818285072e009a4d4c38305be25c24d2c39d0b1a1e72013c03513a626a4013849d084a26943fb4fad8bb21eea7d3c5db18713e8e38c87b89f3b0b243aa49a5934a009c17182e10fe93e562208d9e9e670f344404efb8ba61eea4f3c4df00c5199e0b781710f750eae07f8c0a806b005c00a801313ce25541d5803512c61f6c4b44035806e00d438386b30ccd35e6160822687570eac4ef89e7806e00d477d49b78f3624465f488c4875726fc00b801500260eac48b89111fb200dc01980350cca1b9c38389630ede25d45f4879b16be0e0418989b292230cec1a68fbc8c0315ec3cc43ab806e00d47e642a1855a0a8218fc1b303520bfa150c2a107f9019e17484f911e101960568b6c80c7019c4d989bf136e005c00a801300c60b94489806512c63e540098015002e019c4d989b700c60b94489806512c618040198035063e0c441898fb107021e744c588091e660d8c4ef436181a2147218fc067136600cc01a8313070226fc4db831f13ce0f240098015002e018c172891300ca258c30083610f3a262c4c2899110122f1c4078f330f760ffc4ef85c1032a1fc45ee436180ce26cc4db8013002a005c03182e5122601944b1857b1af2270c2c38911002e004c00a89b705ca1e44489431f8026005400b89b700c60b947f04065806600d41d5831280c7005c00a801300c626dc7f689be80c7180403389b3137e01940318033002e00540098035063e0c4c1b0896307723e563e88fea86c3180418f89bf06c2273c3eb877f13cd0d867ca89df00ce26cc01980350c020c7c00b8013002a0c441b089170f9626dc6078fc91252080c19088a712821dfc4f38cb91f893e56300831f137e005c00a80131daf1f543ed8fc113cd180603389b30676180218fc067136600cc01a831f115625fc7998ed713bd3bee3588662863f005c00a8013063e231c4048efb12aa3cce03389b30066005c00a8013006a0c441af89170ede1a5c7ec89d29df7019c4d98033006a3b5e1b183109d0f161c3ce4d0f8fd6303a18fc9b70646019c4d989bf006600d41898381063d271e1ca8e8684f70e5417f81ff84f60ff2033c013002e00547d381ff138e019c2a789ce83ff019c0ff80fd00c600cc0188cb5822e3e542a349db8b1e327a3f3c6a90d0907fe0098015002e1f9c4b189bf136e07fc4f383c900ce273c3eb8063034a0b7419e80330062045c0758323114a26643dd85c71fe91f9e4df89b703fe279c1e48067139e1f5c1cc8fb10f3a35a44c8880f0fcd07fe3bf81fe9377130c33a47e7937e) (ReplayFast.packedGroup 6 0x33fe1ff840505460b4267bc05f1a91322e02f8a650c8a02a405387590e5a322a668c42f0a41333e16e832499771ccc6414c998e4a2e5415686be979f29745a9c05d1f99017e02f8a3c927f345c3dc40618b1e1e6202fc06100be12de02e8a4d1e0a14ac2a78a4106ba26546a9405f80be018402e8a4d0fae297425b8a550e32154c5228d030bff03fc2ff480784fe0a1420245ff8d2228c44ba8899126218c405280a30132021c04289a70112045c08e8fc501920d644958395145a07446658f45060e12741cb83991d7d12de03084b71d7229122dcc27d05a1017e030805d149a17fc02f8a45100e01842ff805f148a017452685cb0d1e1f5c0438085011216e461a892b0f6e343c4cb8a6117d233fc5c445b980c2017452685ff00be16e4522405f8d1e191402f893f16a629745e78a550d2628b41ad8cbb1a1207d25e7cb5319ee29725a9c68f0d2e1a445168b5314a924fe34780a7014624fc52e86970d2228b452a8353193124fe3478c348d7f18c433b45ff80ba29343eb85ff078628e402e8a4d010e021404487850f222984524893f0b8e34622ffc6bf179e29746678a450bfe354c5204ccf979e29746868060979f017452687d7179d1afe030805d149a1f5c35f8a2d19a229745e7c97714630174526876f0aa6333a35fc06100ba29343eb8bcf1332265c4048be90bea297435f8a6119fe2d7c5188d3786ae265267fc6a51a9932363748633195219441c0896f838a0c3249fc05d149a021c04280890f1e1e4452c8a490fd716046b34771837a07c235fc05d149a1f5c5e78999101217d46878a5c8beb0d3c761406180ba29343eb8a350bea28b41a186bf0dfe29540308a5d1d8625cc5e38c8c8dff0f243188693040636bc33b40619a1e018235fc061146a17d4516834300ba29343eb87170d7e26644048ec314ba1bfc67f8a548dff1fac6a746bf92de018651a85f5145a0d0c1e4805d149a1f5c3d980a9014e021c042808914c2018437f86e914b21afc3aa87570fe61a943b88a55040624fc4cc8cd71a6d24fe1e480a50146229419380eb02391bfe0308a61146a0f24043808500ba29343eb80891a3e292437f8a59127e1ee44cb8be90f360e246b0493f8f66017405480a70e2e1c643aa875714aa1a943f946ff810a021c044805d149a351c51a406194c2191402f80610e2a28d404280870112017452686e71a751afe38b872b0f7229544cc86310d26080c49f45f5946a191402e8a4d0152029c043808500be022403085f50e2e1bfc52e86bf0eb21d543f586e70e2a351e5308d3b9a3e34de3c68a489a3f1f5c2c08c5d19ad342605380a304aa06f412947a384aa094c0de81f48dff17d438b87650f661e8c52a871914b21b0437f496f80ba25bc5264cd78fae171c62a46ff80ba02a405387590eaa1bfc3f947a38f66017405480a70d521d643aa87a30fe517d651a805d149a1f5c05480a30bea29741a28c8d133220243b7868f0d22154c52a847908b62912646ca3507922f3e02e8a4d0fae1ee22faca350792017452687d70f721afc51a83c9133217d45e78a30915329042ffc05d115117d645280a7014627b40fc836504a516e66a98c8c80bb17d469d80a50b7202a43138085011217fc5328cd70c0e347c02e8a410b72029405486270bfe02240428a6519ae181c5a28a511fb229842e08fef147a3424220854308b6295469b8d9f174207e44b98bc718aa1eec51a83bd0671342651e805d148216e405280a90c4e17fc5328b4514a23f6453085c11fde028c23a847908421a3c68486c1174228b44ba8d51126228e432786e91a8d3fde0a683fe9feb032418080e514613fa61cc8dd185ba0c0225bc4b714b916e602e8a410b3a16e202ec05d147934be1ce8c438b2e1e7202ec5ff14ca3fa452e8fd914c21f4428380a9014a028c043808500be017404484b7148a240c66b8627149217042c384f51fea310c62a87bb146a0ef41e180ff06aa28e408b83bb1b5a03a41bf801f1ba1310e7ec8a610bfe29943e88fe914ba029405484b71206189c04280870112335c524858709ea3fd45228d031332265c4048be918861dbc64f8a550d2a34ba7fac5c1096e291405480a50146047c08e80c901fe150c51a8c55133211d447d84210a39336e05280a300ba047c08e80c101d1310e66d85ff14ca3f6453087d10152028c681876f0d1e310a7f9c345064d3fbe3e585f49fdb07941894feb8e4a2e527f4c7f10be93f9e1c4879a9fc70e6c1fe4fe18d462d4266bc0a9014a189c2f084b71489333e1a28cd7199e29127ecc7ef0be93f362aa8a4c9f9309fc1fe4ce78dd2194208ac0a501460cec08a80f719ce28d27e3c56d0d921eda6bbc91107fd347605480a70dce1ba468e4d158e5a2962675c4fb1c563bea504cd15096e29942ffc7e90be912de29580a9014a021404487b319d617fc52a85510aa6290452685f51f8e29446bb84b70c4e1a3c3b68d250c0e28b43f78a3d14c235347e48fcd141203047864fcd814e028c10d835904a53f2605280a3010e0214044811d022e0d7c1ac80c9125628d416e83991fb93f1e3508bb49f8b0294051835502390bbe3ff82ee9f7b047c08e80c10211359637387548bff1ecc29580a9014a021404485510aa6290452685ff14a2141430385b90c4d12de2958ceb1aca154452084b7146235d60728522896f)) (q (ReplayFast.packedGroup 6 0x30c45994fd9956a1f54562448d80ba10ec5a2865f0cc627f4258829700dd1076268841d09192ece3578bb29c1b077c70640c5830e031276bc46109d23b5a7e7c5870f313f3635086849f8b1a445494fb1856e1d527c6c4570a893dee38c8a94976b1b045da4f75990a0472798c4f10c4d3c1e1648fb890c7218c42d4f0590ee1fda75ac5730ada05dc7e74eaf8d821d6a752c2d50ead040e081808a9cb306843164de384e60b426d3c2e511e23c6a6b8c99716c135be1e982e50651358607a808a9abb012c5424d538f32316c62a4d5185120b6a6a7c0bb025535366968c5b1fcd352610a82509a87088c3424d3187a634ae4788d25932e1efa68ccd191acd348e7f38d1598b617f2683c7190dfd340e5e388cb0f761edc2b682b109823272512c6331449340654282e5150532be19e8cae99ef3e5c3cc4cdb957e07445354ccb831a0faa062c0c50275330e02e801913ad328e6f18ae30b0e2c02649c0fd0a8d322e10b8330990b06940ad804d023531865f98988984b017400d801d0032258a609c47708f212a421f4bcf831a2e2a5dac04d04a52df6161805e96a7041c2a3405f80ba017a1b7c2f106dd0206178808094531b145144b478dda34aa532c4f51d490dbe117836e804f00b40134a618faa3ec252ec0411f1902063d9808094b300fc5be4a51867a3572526c34d199529064ea8eb493530d244d449c78692271a3fdc7090ff525e63498978947b18e46614a398d26318251ac7371b4d28b60208f3093871f4469e49b388163dd20dcc279037124a615d8e58806f06fc01b44cb88ee132c23d490b80ba006c00c801d125112de02e801b003200744b44099990a017400c801d003626ca044c18f0671021e53e821b164d021602e8c1280bf006c4e1405d80be2944359805d00be29445da890a80bb28e451e8089010e0214516892b00be294402e8a4d01321f741cc86e714b2198452081c50b1e12dc51a8c2b022912de04c86e714b2290402e8a4d096e340252cc05f184a2942522c3d31c3d28e6530805f1a6128b602f8a511a922974481c3631ab522a61cc8115867a341a053c2ff060e029617180d2814703fc1aa833481330264520805d149a340402e8a4d0132290408a805d149a28f43ee80a3014a26145e38be9010e021404480a7148a22a45328cd7079229243c88c93147122a602f8a5914a1029e04c88a8814b01745268a3d0fba02640308a40814701745268a3d0fba029404c8a410b1e1e6419d8a3d00be294405380a3131620244818a5d069e28b40f58d2304a9240e51e805d149a240c51683430229029604c80a50676336a485cbcf148102960448087010a24ac04c8a4100ba29342c7854f148a02944c5890b147928c63e78798814b14ac44d8a3114ba022404380851256017c52880a501463c1c16e8a3d07320c04064811701d635745328a598d622f92518c09916a629024d3c38f1fb9242e3ee8032822b153c7834099822a297404c805f14a21ae635c84e09207017c52886b9014e028c4d345ff8b9a30e208ac9030132017c5288a5903be242c06c81151462017c5288903013229640ef890b01b217fa52cc089010e021452c892b0132017c52880a70146322c5a3805d149a1f6402f8a5106760d646a18a3d146a1dbc1cc82dd12ea22647fa4c8b8132322c19d8a3186b228f451a8089010e021452c892b05ba0e6402e8a4d1462262c6b78eae946328c42914c8b8132017c52880a701462d1e35a825494b3026402f8a5114ab07ac504c0e506be0c42481c05f14a210d4504852b12061482518c57b00ba29343ec8798934f07ac6514993871e1e6a270c3650ef10266516809909c2349452e4987879227b2054c28104fa08f204cc4e114ba02a452a8a2d00ba29343ec8099146228f204cc05d149a02640438085134e02244ba897b12e62fa44a08bc70f361e642c885930b0229243c487910f1a299451c8a5919720e4431c8719040219d43db8f490f7102a627080a914ba35c402f8a5100ba3ae45a340a980ba29342708a5d0fb228b451a83470ede25d45f48799010e02a453280850112017452685810f122922054c4e114ba28b451a834700ba29343ec876f12ea2fa43cc8085010e022402e8a4d0b02292452e8a2d146a0d1c3ec876f12e62f1c02f8a510d3a02a451a8b611ac102a63d9805d0f2a02a405387170fe61d62270ca2d130e017c5288087010a02244c9892b0d622f945328a3d17120e641a4898b11361de41ae8a350a460b747fa405f80be299427087e509c233dc35e8c8a8bff0294051811e89c3017c53284e10fc629746a485fe83e307c4189481b81ca149a2ffca611a0634543748a3d010e0214044892b0732138451e8a5d06961d2440d87cb00ba29342a98a450d823ca45168a5503a200d42ff8a349a07340c68ac4e1147a206c3e58a5d010e02140448a3112ea2fa46a48b5f1255340e02f8a650152029c37386e91a2a1d5240dca5d00be2994322868f0d22295440d8ed908b628265048a4489c3297402f8a651a061a3c2708c8a9a07297467b8d031a93017452685551ae235d45204d4781ca0c4a681c05d149a29843ec8d03010e0214044892b147a351c4ba8be916bd351e02e8a4d0fb228c269dc3991ef634764c5879a988324d46204d0d803e03a265fc3bf197d34261af80e51bf9340e02f8d1d14c9) (ReplayFast.packedGroup 6 0x43ce53885f51599438e54085f515b9438686f90e30cb643843c6848ea1db012c8628ac4a1cb2adc2aa8abca1c7437c23784670046108421f83b721c601ac870806d003e04ec2bc878d21ca006c87683eca1e342b485e90eb0b82194c4978bc70f760f461e88aeea1db0b1410f87830b820adc0e283bd0d1e43b40fb86c316aa3f74856878321d643be5108652a17b42f459a50ed8f0607140ee86bd21d928863c1892f126a2f1c4c687bb1b3a288459b50eda15a170434787570f961fcc2f090eb0ca624bc49a8bc712f61eec5408add0bea2cd2875cae515ea2c8c874c5512179439e4978935178e25ec3dd876f1669439600f813b0af2006c15b82c50f861d5a870d0e121c706440c48578a1c3006c04282bd0385437e3c8878921bb024c04a83f0a1b7436429150bf81022b1c5358abf217e2b0a86cc157027543360258ac6a16b42d459a90cd166d435e59b8b2f1a262ca261fc2df187d03a608d811d02b603a286ac6390ced434e574863915cd40168028a74a1a32ae42798ab6a19f119c2a250cd8fb22c62865c627167142968528ae4a19342b4863c65314522a540e88a7aa18b388c3b750c3965a2c7c5128b32a16b430c85a8b32a1871f343e98b16a1832cd45408b31166e2c8c54d90bf8dd229327eed08b1fb942f65968b1f164e2ccc7d18c2f145142ee5c28b748c1f183c59650b9963a1c6458d5095a12a2bba85bcafd0aa62c5a859d0b3166d42d63e78b14a1672c6459a8a811646331c54d87d9149942c61018d1280630b7401850af966e2bf42e58b16a14f429c57a50ad9afe2c7431c8b1aa15317cc85450ab95f6172c58a4b3d967a2c7a854c5e31671429e2e58b0ea14b163c58750a386be0c32850c34b213f0b745b5509d96be1e64565858f15a1426e1de87b896ff2dfc19050999652161c582509783a20d2411f4bc58d221afc5e2876ea12b155458c43d18aaa154458c85e115fd0f3e1e783d116b1424e10090918e3a19da4a4c01b1291423e3ab875105660a2435a82daa11b0e043ce908b98122b643e88b349a9307746a450898d6a4022843c2ed11990c565a780e50a4612b44d7801303ce0c52842c5450a8e1184841c0fd1985420635186849ca30494728505588b6415283fc2c1044941f62fd85f900bd41ee350848ca0f30e3c4c990779e420dda83ac21706710cde10b8336a0e30d64838507397d63f9a80cc73f203141c61f4906f81f60cda3f3c7330fcd41b622f8048a0d70e641ff5069856e1d5a4a4c019003a2522833c7350e6e330a832c7590ea20a4c16d506390be207a830c7a10ea93c267848990a0bf0d4c6de4025803a006400d8024a0bb2b343ef8af2a0b71f6c59449d78e761ce44eb4c8b86a6322a82cc06f087a148282bc6850446026282ac6af0d0d414e7fe8522a0a32fac439504f84460f9c198504d8e6210b616b8754854f06a4153827508593f6e3908fdaa0971f4c040504981c20c3a821c76f0aa2155457a8b0f208629dc823c34f15a5411663a8084a087013456983451552338405180ff0342085c63a805ea08307e410180a3155140fe2908523086e038c037503d8a462b92431c39905420ff417f827b046210b6106886303ad01963e883c90ce218ec032427f87321f44463898b13320fec1ff8b891a7a09fc64a814d085922e61fe88b905fd40ee361835b0ef140e635e8be49c6b1f7471a406587320cf416e87b91332265c4cf889b114a2fa44078321064634f45af827b06020c7c0a8849f00c940de0d083e901f6064a81ac1df0cc5344e38c8d13197140ce5f4887297e726243188bf29e9b25d45f4838f05be3d34406426784ce006a818c1951a111d36313874d0c5140be3508098a05b11fc4404cfd861a33f41894b8f8c6632a43748b8ea05729c434b8af4a05329c41a78acc993b1ee45fe8c9c9f930a147e441ff850207fa813c34305ce07ec7d5502586760c44711502381b2148a810d02114ee1a5458d50218d221a5c53c4e3996421a5c53f405d80ba38e272dc05d1cb53ab602e8eac9cd70174735401380ba004a4efc05d13bd275e02e89d693a701744e949cf80ba273a00dc05d0035006602e8018803b017400e49af80ba26ba3d0c05d0f41303602e8c0c8b6701742d9461f80ba187a26fc05d09bd0f8e02e83e2889f0174227426980ba09a25c5c05d171501be02e806ea03f0a1445e4b6b8d2a080c5b5876ea03b1a440e98b9d050a0bfa80dc6a70e6a406622c8686a02f2c2c77d8b36a02b18c4348864e99c30d6467045a580ba16a42d2806ea02705747c7501180ba0d7c68480e50a4a068c1888523095a079c037500f86aa400e072900299cf18cc673500d852a07d2805c3591d153d5e14b83129c37017400e8f5692ab01744aa85fb0bf200624aac05d0bf617e400d8e1b12a9402602e81eb1efa198c2578e5aa00f1d7c1925005954e080c5884c078fe2301a1d3c05d074d400e7c7831120030a540b283b89fff0a6414b8314922324447f34f5b906e21425e7c05d003a3d6a1d2c05d00261c1c6df427d80ba0cd43448bcf0d0900c619f82030d2618c40e88653125e24e449d8b6710ea2f5435f867906420c94018823d05fe0c0c262817904fa0fd40a7882707493ff602e85ab0b5e01ba7fdc7bd1ff333b435f491380ba006c00c801d12253fd641b88409fdf2b5c3ea8b2c9fbb))))) (q (q (q (ReplayFast.packedGroup 6 0x44fc26d4a2592ea25cc4988bc7144a1d3c3dd500f958e0f4c558474f8e920f4c3a744dba16a136a72fc46f0c4928965638b29165e2ac438c8b608e9f1d3c55f47498e922aa23a7ca2515851d265568e131431136e4f8804b217e2b121dbd0cf167109b63c480c3201e44cc7ee84210d1e367472f846708de1a9c36086270c4a3d4c85e87490e9e09b46ba90c11c4a363489d8e1521922a12136c43f076e01b42bc896509b605fc00f8019045209b41634e5f8d1e10847ee8d9d08de1a9c3608625215a42f48128d752182389489d876f12ea24c470a86531452397c66d4e159c2a2afa812c6c10d4e1a3c2108d9d087e0edc0358579018a0ce419981f906760d543b790f112f644ec4a08cb914f22b041b78a92a01f1e247ee84210d1e3674867900f0d4e1b0485691391ea642fc4f8913f0af64094648500f8d821e24867868f08423f746ce86a7215a42f485f89f1227e403c64851419cbe2b1a89fcd75167144f638c8d2ca17b3f745628ad9078642f289dcac307862b5a89ccac5155e0f4c85e513783a22a6289ac5a7192144ce2ce8c90a04b147c8124f53958e2ccc53f8ab115b60d1c1df8f52a04b449c8568d99131624cc4048b3d1452194c5968a7b038a409476150c9a1921ba449a897b131a1dbc4c98ac4a2632ba4897c555162544b61df8ad29b3316fc3ce8d671b31030e3c880c2857b0af415b829aa2572aa41a08a90a253155453a4bc19782358a780cf0115e9427e5928a7b213e2ab2893d125162e2ccc3ef8adaa24b449456c87dd162944963ec87db15a1448e0c68cc292db25b455c4b6b868e2daa890c5a300dd447e57684f315f9445e574911715dd446638b868ca22f3e8c573510782c6059418940c38d66030a854c3550621030e3c680c2a0d30e3c1c48a869ea72b1c5588b2916663d4c53f45bf957e21cc5694471858a41a208fc11f162e1f5c56d411f8fa21f3c56840c3823e11c43c480c30b7e147c1f8818d0306045a2dfc0c3023e167423787890b4e1af42df508d838a194a2dfc2b7058a441a08fc783018612b42388c9108de10843c4908d0322047c00e86bd2151047e35e82b7058a02540c8811f0c0a186c3ab411f8b820ef434785e10b7e42d40b1815f21860cec08f508d8842030c1db846708de324484686bd0a8a1e242bd90e90d1e1a9c36091170e86024c1f851178046136c00e8183222e1f2c31690b4a22f06341de90bd2232445a88ecae92237154457c5119998e0ef41f68f0306762e844ba897317d22f1c3ce8b951b321ba485c508d8d7a423288bd0ad0f32262c4c28933178e2dd432790b90f7142362338545211a43a65768afd0aa22cca846c0c3095a0b1423382c10d1a0adc15e8545084211bc3c483bd0d1e1b043ab87cb217a15ec6ce90e90fe607142d1806f053642344c58985126620245e38ba121f22e541a790b9145229ea061c78d018544561d38312a2270d143b7511199da3e8a887c31f10c544365978ab11652358c53f507985be41e2061c6b30185279e55189e714e1442e712876ea2132b1454b82df06ed441e3f98756a20b2bbc881c55115fd440616f838306ed43fe31c8e2b1f4543f657f8551166943ee0258ac897772eec4dc50f995ae3e8c56a40c38f22030a81fc7190f7d3dee81f899881871e0c0614cdb99b62a12297cf7b1525087e00e8019137d030e297878907e20adc16283ed21f2030c09dc7f11ca5030e09d852f0f120fc406183bd07da1704160821f1fba108434790c30676148c19a80c1085e023287cc46f0eae1af43f9452f812614ba061c13b012a024424780c30af143de59790e78e322ca2061c0c30a4543661af830e82771e4409d4b4983e60a6a59fcb3f155e0cf456c4b3f967e2d22861d0e716ea1eec4cc88090ede430a09dc13b21b206243c483f0a1b304ec1db85790f123682061c0c321b136763c187891b3a2cdc56e8cc716ea2d5c7f3413b8d7a119c16082c50d1a0adc23783bd0eae04ec87850f595da155458b50f18d1e10843c487830f961b0486050ef8aa22bf25bacb75166d430685e90ad1c4a43043b7897512e624c444c8bc70f7242e48648a21958e2a6456d898914fd25be57281f18aaa2c3a09dc78907da119c16082c50d1a1e0c3c482b701220edc10f83bd08421a3c7ee90ef00d601b42548e490eae1fcc09d8579144217841a9896f21e104ee09d80c501862f440f850ef88ce1a343c18789076e108421f802108de1b043ab87f3144225943134a218d1e1e243c18fdd217a42ec2e08a210f7617844cc899710122fa43b7833b21c243cc86f855115d943868218ae4a1bf323487990db8aa22ba2724c06b00da0ee210fc791043d196e56983991521087e86f852f00360af4042821f0cb6070a297c1910312392210fc78d21c2024416082bd0386007c86f848f21b611bc233821f0f121084297503f9266194a297c2b7058a1a3c29787cb0ead14be29181c50b8242b41de903f21de1eec4cc893319c6194c55f8b1b163a2bd451e852f119e039416f8a90a07f0ef40e285c1215a152487787bb133224cc329903f01fe076c87550ef877a43bc59150dba1b615e210fc2c508ce087a870c79121c142ee59b8b232176438a875ca7716362c745548fa319da358a874cfdd217a42b48758653125e24d45e3893b12f6438c3dd90f321d214cc5748a3d15cd) (q (ReplayFast.packedGroup 6 0x2fa43a683bd100a1c6465c8a3d230607e422085c10a8a1e446cc87710af6044228dc68f0d66442c4b98bc712ea22645f489311c4a146c4028719213e34b48348ad314da227c543509f8d661a3c885897517d2389449888990a361d343c88e1519b6339a28dd0ad163a2b5c54a8a7b15d243d4863839903a2146c183480595262b5458d8399195906a68858973178e25ec4a08975129a2fa4498874d215a43ac84f8d8d230a460488690c71932339c3da86e9197228f46b38ca90812126c14081a917261b74261880504bd44be88e8ae90bc244ba8d5cac10e322b0a8d4cab71a5a2b2a8a6d14d1509469e4a8899aa34b18ec33a51a3871e0b7c1ba51a18b3a35d28c9d1931669467e45289eca32f1ce43e4519587c20f7c00d509f9c4a46548c2909ea2c7080c6b182dd17023eaa84fd09f1529317662e87b89c37006470d51218b3e4482867c827110e0b4a412c1c705c207f4412474d9c4a442c4b98809178e433a088c331067204443a650cfa1f21ee429790bd1f46294c50b89d504fe2ca285eca571436276413f8b2ea1432ca453f8b3315b62ac48508a9887770a541dd50518d4e030a6cecefd18ad15de55185511541030e3c180c284db465c57240c38d7a1a3c210916304da030c2bd8577219e1b043c487910f1a3f746ce90512179467656c8399152d46262e58adea2fb363478951638f2210c48b15051a1d245648289144a2ef29bc1018aa0a1eb2cc454a89c315ad437e2a88ae6a1b7436c596426d8f2210bc1364cc18dd22b4a4b2c049008a152a2bbc57701851d3e3a78a1915291d3e50c8edf14f511be08f8b3716321f7456e40c38d7a030a1dbc7b70e324632061d17d01860edc010841b12ca11ba1dbc42f076d030e3c180c309b71e247ee40c38f1a1e243c885c122fa10843478431018610bc35386c10e9e367485e8cc1228e45dc19d8999132e24cc4048be921ea32348ba40c3a2fa1e443c4878d0862170406184210d1e178421786a70d8236748bb90bd1982451c8c484db067626644cb8331126620245f481f921be435a896d12d157d451e8a387b6a337466459a8ad90fae2c528ccd1990faa1f4c568519996321f7c56e51979512074453751958ede25cc5e38d550f761c648c05193955e0f2456c519195a631545544b4d969a463e1a2834714d9133626684d90ead463656b8c551559462e2a88aeea313442c4ba8931215a460c8bb852f0ca607448c3ca790e3229ea8c2caad07922b5a8c1ce251aa944de89b8a7ea3032b541e48aaaa2ff253436e517d8f2209b2875caa915a60f24875517b95a61ba456b4657838a195a8bcca2916ae32a28b3cb3314fe2ca456d871922cd45de58f8a7715a642e48b35175965a2b5c2fa8a7aa2e72bdc5388acd15f2341c551517195ce29bc5658ae91a0e2a828b7cae722db154457b516b95ca45a62a88af4a2cf0d3c6aa426d8d7a09b28b2c223066136763c68d9c865333bc19451638d6e09b28b0cb1b14f22b544c48a9290cb07444328988a2bf2b541df8aaaa17742ec594426d8d6609b268acd1510e545762a284411479456e4398c5b1a5945563ce906915922a144e18ab4a0a341448aa5159956e455e2a88ab8a2ab1dbc1a7914e9b2b080c6ca51538f3a41a455e8a851b2e2ad2864d06921922a128a8c0fb1985453e538855114dd45366968a86a2972c4455e913d15a1452657385551621451e3dd913b0e3244fa8a2cacd0aa22b2a789cf131591450e5638abd0b1e2ada89fcac107862b52855c3c915693c568558b3492db3c5457747718ee234b4563896d157944e6037913381c6414a133c267038543c654d834b15b943b625b89130bfa2522873c353061943860ba812c84c30dec1bb82a904c143261cc8ab493cf2ae45518acd077e279a237c46f0c4d431645288b2a187418c0ea50bfa17e2a82860c2e5155d2e0e5c1876e8183030402250bf877e2b2a85dc58f162142ce55f8b61155140965608a15155539265548a9106820c02711c1db038504e609c808a9b0317842a24d0186b236f2660ce23217930f65508555154d043e19c810f066130be0f081c3051a0c4a5e0c0f9008909b63c6826c970b2ad41e48a9c8e9f1d3c5bad0b500951d3e5628abf14d6336c5638a8515822b241a6874e944b0e3c1bd474f8e9e2e8207bc0f700891dc656e8acd19822b423a7cb851e891d266c08d0084db1e0c13643d187a62a82136c78901861084347826d0b820f4489985e10d4e1b043b88b750e922c7c5968a7d16662abc5938bc114511d267ee84db96ea28943a784db218a28747a9899912661d248704b75a15a2c8c5648b3515fe2cdc5ba8cc716562a0455982e5125e080c1a38f6b0a7b24ec5b3853d0cf11dc67ee8421185e17043b88b1f165a2ccc5938a290e3230f23b8c421226630bc2e087710842388c6ba8e248ee3108461785c1087e01b47248e230676389419887710619388e861876f227638544ba897312622f1c51490e70f6d30be7ee90bb16691d3e3a78ac5163e2cb45998aaf0dd228546178a188e9f136c6ba8e2289b7430c3b7900f12ea24c43a743d18f1242d413685c108421a3c2bb84670d4e1b0485684db07a244e451290ed0ede35d419d9025087d1d263a48a29068e29ea812ca1d1c9226641868933038a194c87043d1966a42cc6ba83d089b742b42bb8b551cce) (ReplayFast.packedGroup 6 0x1fc49114f3989763ce41bb523185ca3e246ca4cb1956a2b4c56b9069196148be1b290cca45b233c13f460d8c1a09fa915c33d1e3548a627985fd1c82265a913d2150ef148965458a99150e172c68a4d07961e2c6453a8ad11626341c5535223a42a1dca910c1051e05318616f8c60a43f26143cf50b3a1662c8a90ec28f05220c4a8f3c01923cd486e3e7804aa4333084183521799de0c9a90ac6bd0185484e2a28afca42314e449e899719723e8c0fc83bd1ebd35363e88d4c87a30f4455b520f8a5e2a6a906d0b91645482e574871915dd482657e87d915e5481e2a88ab6a40b2b1c3ec8abca40722cc1bb507785ca0e247f383bf20ed3a3e7478afaa4032a545d78ad6a3ff24ac25b8baf12252e961fe83ff053e05ac5d24833893620ca8feca910c622a4a8fdc2bd07d547e60d18626a3ef060c0c6811ca107420c2a351efa3de2c9a8fac9fd0f4147ce2c78ae6a3e342fc8bbcab722ee387c55051ef9b2a2aba8f6c2e511e147ae39d8cc2a3d30d344e551e78036007449051e58dda25e218ec679063a23328f1c093012a1ce41f587c8a3c341a43cd51df90e62ae24b2c96501f2151a061c789018547760b6819c998b33147d151db951247662a88a8aa3af2b541a58a92a3ab0d7c07081a31bf9474e6af80a31d1617cc2fb80849fff3ffc2d251d19622154c57b51cf8682329a8e6c15b02ba0c3a8e5c0b301a5472665b8c9ea10f395c84387f4a387110460e40c38f06470c4c580c3166e3f7456e86b30f222b247f3878d198d471e00582eb03560dd41bd83c1025947162228882a3873f7435980c316462cd440486c121c5470616f88cca37f228c19051bd8faa45124aec01d12b9030e3c180c29d9f24c444c8ecf11e1030e7ee80c2a3770e0c1a583fca3732ae416f8a8aa36f2af416f8a8ea36b053467f419b83362a128d9c1cb04c1030e36080c2a3632d1c5ab8f66a35f16443798798a35b1afc15687b88f5f1bd43d75183958221cc56a50a78e2e2e52477c8ef214d030e3c180c30f1a2b643598b1f16662cb43748b270e3235343c88ac4a2cf262c13f853f879614fa897c723088e19d2894c1f90661436e1f083df1c35429e5ac80a1032e185a030c6f3084e2d5c030504794722d5c67c504382a20c1a7fbc09d013e100a5e7c019179d3f8e0258abc9fa315545684f33947e3c3e2a88a429dcb44a453742a39e1e2e5415182ad04793a062a88a7099f31bd41cd879a988717342e78b5916de28a62c9839d0f39237610087250d7d20ce24f864e8f6b25fc407897517d20e747fb879c8e9b2fa449886f31fa2405228dc041007e19e2061c78d01850dae1678fe282230e8462140c38d661a3c856811106d62c7428d874d22ea25d44988b4f0d1e108467c80c28e9b29ec5928b1d215a1e0c3a68973178e2ba43da8b2e8e9b1dbc897874d22391ed63dd87b70e4a30e44ec8a1b14ae25d44988be91472109c56b853f9a5e3cca28dc36b164a1acc58e8111215a1e0c8ba897512e62f1c59785c114f61a3c28d91a11626172c57c853f0e9b0d1c3da453f8b82468458985cb15f214fc53d868f0e9a1ed66af8aac8e9b25cc5b3897b1282080c33c8327088203ac2a5453f8f2244ea28dc5c115d2146c1a38aad0aa2357c57c451b95ae24c4574842712f6250464c897316ce28e45f489d91436295c2ad8d2f0e9a2dbc5fe8b590a36177429f8af8884f109c379864e8a7f2ab45fe8be91a5e276450d8a5716de2d642e783ab1625146e1018679064e14fc0bd851a8e9b2ba450d8a570f6a436c3a6436b82221acc347836b14f22c6c46e88330ee123764ba85f515a920ce4988be91452359c2108515169e2b9a3b8c7831651104e25f8fc286d70444359868f0ab61c643b8836b135a28ac20987b71332338c51e88330f0629fa419c7b7132e25345f48999126634646738a2919522e4c24d828102a612f47408fc288271e0c2e08a2b135a29fc209876f067614e449e8a3d088214cc2a28a70882725d44bd897312622fa44a08bc719ce28a46b38ca9147a32647d182810936054c7a4436ba15a0dac3c1833b069e0d1c56d8a9f082614e64988be919190dae3c1836a88231e1451b436b8ede25cc5e38fa312f6250451e89750e322f140fe820304023554178855b208605f4261894d17d200fc516882b10f2237420888f106d620cc02c825f1dc91046261853908221122821ca3b1a5a1e4451b436b86d20dac65491409067238c43c88328ee31e0c3598a770e320444856868f1642410c8238ba11aaa25ec4a087712342429a821cae5208632e48209168a08725044bd9042a18f1e14560509f8fde31fa088c783022120ce419800d090e1b6c37186ed1efd371e7bf86e29a7f23642144b878b3a31fa3b8cd550ee219d2402c719127a265c51e87b70ee311046e3474d974225cc5e3897b1282355433a8b95098605f428dc5551245104e49e8975132e32e43b78fa303f20cec69f41a983a2339a088c6b3215a1a3c2ad874d221625d44bd8931129a25040888a5f16522c84597914115b629fc8b390f7153232e451e913706d20f2c5a38a4d098628b432986eb10f2238c2048f7f090e2e1a088c68f0d66442c4ba889917d224c471290ad0a36044458e8ad7152a29ec87a90c7073207442bd842108260c1a088c55b0d1e1acc0d4910b12e62f1c4bd894112ea))) (q (q (ReplayFast.packedGroup 6 0x17843c8922283df03a43b2879103de179292bc6390db9495616e8e2a858f095c16352538f76316c3cd515b95a61f448754cc19c2646141e48cc0925b24ac5e784b7003a242c6c8915b125935b63e88d6ca4a3225c08a524f8cce0ffa926c2dd067a4692074c78901d1482e9058ae6a497276450d8a57110149264e88a13149e220291ec0ff06ba471c745523b85ae085c12940e989b603a2912ccef1439357655e923b15a1092e563923d15b503a63c892230b8203a43c1846f09c2433487d804b1aba48945358a9d1dfa2872074c24b207603a2916c75b0ea20ae416d4ced99da32e2914c9bf01f215228bec6e91529393e16e839907920cf478d8be9113223c4727879c89ef07d427b43b7876e46043dd50ab8646184c855504b9596329c54440e981fe0d743bc80e908da1522074d17d01fe0d7482580e8a44b012c55a5111a22228f2910cb250dfe29ea653c33d194d42c656a8a6d21622b5a908c1e90cc147861ef83e100be0cd263cc0ff18f1471e0428334808f0114023833499e333c43dc51a59dba1e72876c6932421363e3f28d8ea1a30ba43fe509f8e1236fa7c1c06903da09a279cc3a71d5a0c3c0f680e100dd3cbe33290510cc1092e3b28791049539767a78ab29c7711148d24e2d8d6204325bdc2dd067a2dec63e46c3901e100a270c6c309c131f616e83c9067a48b24d5c2dd19ed17962f28913150917962f289138fe231422f2d2230bca2a6c2f385e3125617047978a87213e348a125c24b167121ae1728e2c8efb228c192477183d648e427bc25504a20ad4116424b9c76092c3c484db15121e0c27b460586ae3a4a27bc46f15362a3c54c858f2449136e1b18e92849707bc26d824b0bca2b145758afb09e62c9c2e084f70c6218ec31e8783166a2b641e1838305be287c52d89dd16663f746918d150bfa127c2cb8999132e226c5f488b10976225227bcb3515b239044cb85fd0f063f72125cb3903df136c30285e70bc613dc0f78ac1122618c431c8abf0ee22b0a0f7c7830ebe17942f185e70c1217042ad8f3903de2754529890b16562b54594829d227e345469187d10f7616542cb899717d222c425d91a3104621fc0dc41ef8b8217942f185e70c7218c417887f10d7a1df443589ab03de1b9c37e8b2f1a462b5a0f7c7f10d7a1df42788c7d0eb6198400d828f049607ba4d5c33b0c621d7c5908ad3149e27447c189ab114a2dee0328faa90d725245918b310ee31bf463e44f789b618142f285c109ee2b9c57b8ac1165613cc720899715aa17f43e8877089ef136c30285e50bc6179c27b90d112262b243c18ab5158e0bc43f88c7d0d7a1b9c3be8b891316233c1ae874889ef1e0c26d86050bce178c2f285c105be18242ad8f3910d6290c57f89c5140e2b3457e8d1507860e0c3e885950b2e17f44cc89971136233c5f488b109f213dc28884bb06ea0c1440f81ab0ff921ae279886b21da2dec56d8b37078639044cb87bf0f1a43da5bdc7cb09e60b7c3b188ab1cba1f4456986b11a523d3c3be8a6d092a2dec54f50ed8f9613cc16f90ed15b6233444b89891a5229fa876c7cb09e60b7c1c790ed119a225c8e387d10d7a31f4694877d0dce29b419d8970a38f2b744c48d29150143b64a487d1096d21ae27982df05e221ac46688f1130a265c8f090ed213f1b9c63ec7f10d7a13c463e4f3985be2b2c51f89c115de2bb41c187d11a2a0f0c69185fd093e265c5f488b11e71181626d8e3b0f121e0c178846f0c0a012a47bc9970bf9181602686c31c3218140c7818511ed393e28883009c070cf408a83010396393a435cadb15fa48a459b44dba442136c2d0909e89b7488c59384db0c7221aa6ecc4f11c0522563fb881f0fea217c0668301060a0d240eb44dba4462b145998ad90706488416f8afb15d613cc5938a5b13ba48542ad88cd0ec622544c28897116e250426d879b10e634bc24f851706020c1419d8349038a0a0c53e8803103e0134426885f04a2471c0fc81d70c9a19e42788dd887830f048805221a4462ce28e9c7dd249114fe3e8853e903b1c8440e504b803e48823a6c7cd0e9933e6304904a874b1acc1d24b7f8fa233e218ac35f062903b619180ef01da2dfa502c4c71409459e3e8916698871f5c621481d8f9e2072032c03f00c9458e34b8d3a9b0b1f646c24c95813e3252030c7cf00c10dbe3d9836ea19f027c867515b8692458a823c7d1208d424e3e8915a9a2b1f4468a4d238fa2348a6a9c7d11aa532663488c9891bb1a4c46e4e638c72424a4d3c2df134d32be16e8cae8b5316a4731517d86aa474a412c63d1049289616f8a24a06f17c481b4fc38bd6357a24ac36922f9104e24a8412967f0bc459f4299892a3f0a031c41b00c5017614c805ca4930b7c2c78f971019491e04e809f080949161e587250f79490e38e820921a949062e58dcca47f02bc1304ed5878634b476a9100a4471e0c911522f8602470444b5223a42a2ea4911522795c61f3c5775223a44e0d8c90a87730f96489c3f2922f244e488c2a380eb242a1dcc3e58d5f06ca43ec6ae804b22862ad46b68a9ca47b2ac46ca8a7ea4772a9c6ca8a74996713fc659523983ca39aa91ac4ad0cbd3e0e1e187d10712231c4c5899907fa3f9c3dc82c90dce3e0a911d223246948de147875aa46b48546278e3b0f1211bc90a84e1009548ce1ab8774a447) (ReplayFast.packedGroup 6 0x3f043c0892c92d7087c00e801b0032230402180970072330c08d80e5019224ac301c3c9067a0b74306421f802e006c00e80190092010c4b5821f004a153c4ae86bd1f0911d607181a3022d005e70d801b003a006400b896b0aa22e5a00bce1b0036007400c80491986005c2a4933a802f180c70d801d003600640618017137e27d200bc01b003a00640248043002e13c423a4b97937e009200bc90b002e245e210805f0036007400c8043198615ec2d6851f0d82309408d8bcf067612dc35987db12421dbc5f6897507020e64498892b172e3d1200bc421003a006c00c8d751256087c35986c112422f3c1a681d11e8a24e449a8bd512f64cf43e58e5f0c0e005c25b91ff05fe0e647e5421f8036087a301ce1b0036007400c80490086330c23c84f10a9227d202fc01b003a006402480430d1e017c485860323ce386a301c01b003a0064301805f1216248434984e1122d180e00d801d00320124347804308f213c44ae847700be330c21d8be503de25ac301854f2671017e00c805f00360074024868f0d114cf63b7868f0036007400c80490086479e34891e708ee11e421d84f112d615544ae533b8036007400c8049008627d427886a708f14ce62a58024a66f13f431f88f0a66b11042a553338f1e2cba07ac0d901ea045a971c04d06be03f407c92e300914cc63478ad50d224aa4569532f95de163c59b4bf797ee2b1c1728ab0a65b1aa4399868308c24cae22f8547265303f407c8c9700894c9e2a1818f0bc9342e92f85e5031e152239fc3631a163a2c0c1873e9223244470b5243809a197c330843103be07a44df806f01f203540638155022d45763e68ba11aaa25ec2e0894122b9419e5db8f2901fa419a5d3c9990f7d03be92180ef01da29745d3471b89061c6c36d4bed97da1dba992ca470f12298a68ecf791a394c8e3c88ab8a64301a42dd531f8b8e345298ec25b06e90e161c38384a6372cdc2e38b0aa633406c6614e119c222cda98bcbc719ad4c5620c8fa4a62718cc56b52e58f1e2c4a960c8a5258525b64b687891b853c4e8c283c92581370e6e192e515bd2e16789849517094c4655f8ac9158e2b0c654930f956a1f445634e139c262ac2663ccc7166d4c365818b0b0dd22c1a985c4ef24594c2655283c9159d370e9728dc2a60f2b6c2c38acaa60b125470f4c8fa4ba323a165c36305954c0e1d4837ea60319541198326a38f17ac31243ef9abe3a2c07f8b5509aa0fbc8e34ef785ba3bda97fc3a7086e2d3a97ec7990f3a12640a2901ea5f731541e4926513314be655385c715494bde56e8a9b15663fa459b4ef787063bdc6504db99b722e143dc52f5956a2b5c56a849522214bce3c28b36a5e307b403752ef84362eca976cca316162c5c2be8aeca5d71904478460d87321832974c4370a5136fe03789d31b7d4b9e22b85f90a894b9627a84f315e14b8e01181dd247231ec00d92e308ae304a971c04502124b860ee821304a14b7e6de821b04f90bde4988ce703962d1c5f486331ace32a441982f7074223c496ec81f1c023d8a96dc43b13f94b6692e8754a5af13d458652d5943a316c8aa47ed87320f244e1827f0fda26424d3c8a504fd25de56289a7152d05be1e48977222505b60b7816d06454b4e12f86e0a5a31a8c93d52cf83da19826e9c4e51ba54b367be8a2ea06715ec81952cb8d463df28dfc967237d3c5e0b58f16a5931bbc378881ea58f1b3c1ba52c583ca1982961cc6706414b063198ad2a57f482457d4e6f91360452068ce6f01a14af63858754a5771a74341504ba0962a8295cc2150fcd35766ae8b10a56f04b40d5837a8383070411252b5825a0dea959cad70c724a8a135c28b04d5428e0f590a2a5630d7c3b8444f9fc2086c9579071089d4abe10d9080a50703ec94152ad8aa2281a896d12d15514aae5738acb15422b9434891129d4f3a9c54952a9809a1dc2953c26903d201ba5a5c34516950e161c28b6e866f0cec19b8e24a54b163c8a952a3956a470454352a18706227a163c2c9058d4a7e8e08972a49b1abc926529d8592101229ecf6b0a7a24ba94dd0210edd4a660268116a033086c80c529784324a56026824ea5271e8469a529186b2013491d528fa446392275dca2f1d7628aa946c04d08c53d5e0428b8b08ce1a3202ec05d1ead4a2e5908c1f165140d659f8b41152d2e6e35d903493670794332429993662e6c14c5289965e18cc590528788aa107a01bc2b3006d4386870837aa50b1d841bb528386aa0cca82dd05b15a94a0616c81e704a920464088ba2a4ff078c330527d85b2095414b8754a4f70d7c804527987ce41d293bcb211532293453f4a2191322fa46cc8a21164149d65968b1f0dd22cca724cb210cb63922939c399170549c610c9080a4df1154239524d84321a1a5a4c19907fd09be1378b489dbb0e649264033873200cc16e833d1db941460af85229fff35d407283631ffe0d8c5a790510ef149b619188a120d549ae58887dd15a945868b08ac09b4b1cf46d2526984fa36f2933c36313291cfe8e681a488bb1cfc22e8682a4cb22946534c97992e006a68bcd170f6d498e3738eeaa4c32b6c1e48ab0a4bf135426c8682a4bb0ae415a8684a4b70aec15f8684a4b324cc32a82fb119d2e2e2f2808517161a128d3c6db234e1ee2911ca9105ba2aa22f2c68916fa1a0a0f7c0e903de)) (q (ReplayFast.packedGroup 6 0x15bc23f8e5081f32b7454f88a3132e4c143df81f90e2e1c647e68ad481df099c5438a9f05ba1f2c1318765147627fc4de87890efe1e2c3c38acf15b6449c55a8ad720d203e456684fb01de17c42f7827515aa4acc44b8ba306020714064831f15a625ac5b14b81809a00924b5c765087625aa18fca872566261456b863905ba191437486911ed632c42108cb7228909d600c8a87146a29b413a8ad30c663ba410f427580321a742788c8e81df1e2456789bd13fe28ec54f82630f96099c543877f15b61d94893878b156a1e1c56b906901f22b3427d91e317021f241de80ef15aa09d43198ad30d3a275c5c542758f162ad43bf8adb05ba470447888971146387c0fc87e71f9a29b44e58ad281df1f2c54f8267150e0b743b2877f224e1e1c56b89bd13fe28ec1318789159e2b6c3c58ab520d203e456691e317021f241de827509f618e44b392b3237e1d8c451893d112e07e418f88b7239e2e8c1808c3f06ea02b40e280c90242095c0e180c712d2101c3b380ee84eb1d943bf87cb0f16478c893827517031cec5a1c01913af06845ee427581d61e2456789bd13fe28ec54f82630f96099c543877f15b61d94893878b156a1e1c56b906901f22b3427d82dd0f920ef466591cf0582228c4b388f115aa18cc7e68ad281f30b742f5854701d603e407e89d70f920ef48e788a317d222644588ea1174630fc1ba8129024a06ac13a87fd1ca24b242c5879e922f1acc246477d8e0e3132112c1bd0449099e3be8c3104ce1e0c567477d8f962a7c3b287890efe1e2c3c38acf15b6449c55a8ad709e20b943be8b811256013480886c115a611ec56586e9084213d43b38f6a8efb1e245678a6d153e1e2c55a82e50f0e2b5c1318917159613d48a290670bd62b542a38967040603ac3be491789e203946ba90530a4a017490e875b0eae1a9c3e287390e762b545ee81a1122d0ee60758bda84cf1f2c56e919918620c6456584f504ce29b418c8785156a1e0456b8b4314da1a3c34b83b91f062b4a5a1ca9f137e2b548339144877313c42d9922d0c5e068c1f14267953e1e1455a82e50f022b5c56e826306be2e043b188ab260a184c0fc80eb009a1b048ea9281023609441f185b306161ec2131c2671682098c54f918f1412079c5a1426395960ee4133879104c50ee63c182668633039475b4267959e099c56e8a9f231e2d0419d804d06322b6c3c0878515ae2ad45c28b8105ca0ee43e591990d8240448ea84f125022b2c1f185b309ea1d4431288cf0e2e17045d343b98f0a2ad4172878115ae2e046758acd062a2b2c27a88cf10d626642e08b5d21f10c6654f8b4104ce2b748c7892b15a630243b6831915ae1e3c3ca833b07722b2c131d1450aaa098c5684319959e463c19d83190f2a2b3c5c086e907722b2c9838b9789ea33da1dcd01107710c6619d82e506322ad43c78ad70a72265c87c8efb20ce2b325a1c5a51ae9099e54f918f16820cec3c4877f0f161e1c5678adb156a2b5c1728b8104ce1a3c3b4933124f62b4c37490670e664ae4566868309f6115467b89690af6408c983426796822a7c8c7878715ae2e043c58ab505ca1dfc56d8b4304c6099a5c0c6390c662b549688ad296871e245a0833b15a2155456583b99f1e03946ba8525095a05942dd42678f0e2b5c3c48acf159a13ec466892f04ce28248a24267838a07ac6738ad284c72a7c8c78b4106762ad417289f51596098c3c485eb0f0e2b3c2a2854715ae13d422080f901fa099c56a93310c72259c49e86790fd2275c0fc87c919960b5c5da42678bd64cb2131c33b16822a7c8c78b4304c61e4c13385ed0bd228d400c42678a8a151c22f846101f203f44b481dd042a099a131cc0b0bc203e407e854520da11840ee821503860064188830d04c603841dc4b438eca3f7456e833b168227d45658a9f231e4cc45a18acf0f1a17846ab92f496872a7c8c7833b16822b543b28fdd170a2b7456d8ab505ca13d45c08999132e233c5f486311d0e2b4c1c08b4297031eec77d85c1159a15142a389f50d82296622992e293eb400c6ba49bf9ac62e0404b496ba28a2b624b1c1cb0016005417f814f1e95257656e8789159d25261f383e920320062496cadb15964c1c27a8f251f9d24ae35d927a924301346af80ff19c20614642490b81fa2eda24acab515ba1d7c50e8495153e4b044cc48c18bf617e400c47eb807a00fc66789f685631edc15887ba8e7f2cb43c38b348cef0fa400c44b7959e29cc4c48b02811f0d5c187408d935e148a045c08f011a022c00c446d989e1cfc07f846d0a95087e34b81a882b716543778798812f0d1c1018a4480bf30e439184c30cf501263af82e105c61ff452c882b0e4a19da023c57309321e62021c34b04fd00e6144824e80631f643f5402589e21b0423c401d8f7239ec1fd401b85be2fca00cc01d0036006400b802506ba011a012c017004a40e44a440258032006c00e8017043e26fc0128d910092010c25b815b06c60d944958bcf00be25742e587d70d7a11dc210843b12422f9c6ce8017003a006c00c88c10072258c0188d0f1215017e6c8801702b60d8c49582dd06ca2f3c19d84b70792006400d801d00be230404b80390fe2303c485892d04060c84452827f0f02258a0adc4b71b22005c10f805f003a006c00c80431986265408e811b01ca25ac0ad8963034a) (ReplayFast.packedGroup 6 0x86c35492689c57086c354835304fa417a711c35920dd018e4438cfe806f1d443a984e900c600dc3724e1b8c5e0614312472f8e5e1cc400c4c2d872a0c0c00a830705c60e5c7cc446d86ba3a2c0518c2d08d938260c181810671377e792879888471fe42118b6e9b830b947c48e1e9b3b495462a4d9583220062356c3650d59346e3e785c71a35037606e808a9b232cac56e8ab3150236545644d8d86ae3c0c048818d044e3d7a6bec72507aa1ee26abc5811e4a3752687caa7142a2af2685c78d083a1b92670c63b1d3900e60ed80391c45336622a842f08e5334e5998b3515b2424c5624ccb88be330e2a285e9196f1524993854499633ff482c4c858302189a620c0e70b5e148a612cd0b0a89302e3508bf3a4be1792494c5c715c51d2e0c78fbc8e0725d44b98be9178e1e6480b8afc8e031c0c3958f291ccd128e395806d0e021d5425189288e071aa43958bf3166a3094381870109de1d52381cb3518162f9c5598add068a1aa43958c410e061d2c7fe8aef0aa23ca457f474b97ce2acc56e83450d523af451a8c410e06187c3a5872b0132067c10a862713be30c457f4c418fde1e3475e81f90e561a0c59b8add156610743c786e515922e1412b82e507124c148628374986315448998aee92531e3c49486e4984b1cac354868505922f9c6124c0b8e561aa43428be718162fcc59a82c9184b2acc56e834503f22b7455987810f1e2cdc5648e1711424c12605c6a90e5637025f9c7811fb924a64948ebc97cf086c3548ebc979f2bac2c38b08974f1cdc39a801892d31164705496196b220c45b789610e9a1c9a2fdcb331a2e2cd2133c5f90bf6116c926801884c72ae41728aa281f30d5474540f5a24e1dfc8cd40ef81de098c54f80f5159a03e41338acf0f121e343c8896884cf03e407a8acd01de098c54f826715b61e043c2877f12d32b5c55a8b8515ba0b944b48f2908b61a9c38b868912d707e4678496995aa43e4248c6391c55099e1338ad701ea2b342488edb15a9124654f826715ae1e3c55a82e50f0e2e1407c80ef04c62dac536849115a618c43488fbe8923099c56b87870f1e2e1455a8add01de1bf44b58c4d1e9a2a1a133c0f901ea2b340778263153e1244133898b10121dbc8338ad50c721a5434888cf14da2b4c16e892b150d124636287950ab603d456680ef04c615ec983858115a214842108b45086e10bc56984910dd22e9c56a8969188240525d3cbb716ba1a9c76b932684cf03bc6b3879d0f322b4c373826715ba2a7c3c58ab505ca03e407a8acd092a25ac56a896712e9099e37786e70d8a1e542ad80f901ea2b340778a9f147626f43d9879306d234d43598acb0cbe10844b5897504ce23e42e0851d029e2d7480f8ad505ba259a4b5c6b3213e03d456680ef04c61dbc8339243125b2b5434a8a6c908b31c4995854484cf25cc5e3897511d63f1a07cc26301f22ad43c28791159e1e2c07a8add0f1e2b5c1338ada8a632114079426789ea2b2c566853115aa22145db86a704cd14c638c896922b903e63b080f5159a03bc1318a9f06d203e456e87890efe1e1c5678adb09ea2b2c24a8ad50a6225a43b7897512e62fa45b3892d15a22f6c66c838a92d31a3c348848d15a524b62c08dd51b321f163738d348a6303d456680f915ba1f1439c873b210512563998f2887171fa42f587c8863f1fa42f5854519a61f2207cc0f5159a03bc1318a9f01f225cc13acbc716ce0e2c50a40f99b1a0da407a8acd01de098c3b7868f01f22b2c2468ad30d222b544428bb704cf31c499340f98ec203d456680ef04c62a7c27a8555159e2b44833878d181643e40758999114a42aa07ac0ef04c62a7c07c8acf0f121e4456e8ab505ca03d4298852d244a42aa07aca9f01f22b3c3c88ab505ca1e245c2878d15ae2b7407a80ef21fe099c47840f981ea2a7c27d80f915ba1e2c3c38ab515ae0b94478896704cf18cc56a8ad30a5641ec8a240f989f603d447580ef153e28ec4ff89bd0ba603e41b4878f0f0a2b5c13389991df636cc0e483b705621c7c415827511e23c4c36386d320f624b213ac2e705d21ff42428e0884cf03bc1318a9f101215443b78acb0d1e154c568848d15a63b0c3198a6d11e2404416e8a8681f3174c3d984fb01de098c54f8ab5143a21ac4cc88a510124c142a8876f0cda2b2c3478ad5092a41ec395931315a503d6077826312ea154456589970ede1a3c2a98ad1091a2b4c761869114da2b5451a8dd9009a115422c8019034203d44b492b9042a2b7434287171b7207243c88ace81df098c54f8267150e0b740778add18621e143c08783156a2e1456b8acf01f22b4c3198275159a13ec2e988f11146265c98287bf03f21c5c38c8c8315a909d60778c310f022b5c07c8ad30c661e0c567919904ce2a1c54f82dd0f96098c13a889911e213d456585ad1d6e0324071830107c635f213ac0ef18621e0456b8785170a2ad456e8263153e228c4cb861301d6151c2e087bf0e32419c56a40f981de30c43c08ad723321e145c28ab515ba099c5438a9f05ba1f2c1318275159a0c7c45180f907173b14309431f8e0e1e0c567878115ae22648338ad512ce13d456585ad1d6e377c3d842758e0e1e0c567878115ae2b7454f82dd147627fc4de84fb0ba603e444c88eb1d42259c4788ad50c823bac0e282ff07020e2c3d8857b0ada)))) (q (q (ReplayFast.packedGroup 6 0x2f9266dc46d17563a7c54e8abd19f62b1c2c08abb0f122b2466d8ab708da499c542857b137228dc4fd85230192180c55a4d598d4a23b266dc50719b6182467d914299b711b43528ba915792e1e22d8d8091031ac45d4446d88da1ac4476846d0d622f944408a85120611b2440ccfb158e2b042708a6b153a080c5648a9d137228dc4fd8ab5170a269a29bc57b1cf111b681c8ac919f64c3c66d8abd1f822afc535888108da2ae429b899919b62af43f88fd9110211b455c8ac9170a287477d8b868a6f2b0454e82030d26338c60e85330a6d336e4408a9d08da2ae455f8ac11592172c2708a6b0d26080c66d8ce3183a14de29b8d7a99b72b2423688811572172c4cc8a1c910349b42368ab915922b0472987f1157a172c67d930f156a2b1c55f8693208e220455d860522a522065608fd9159211b455c8e530fe22af467d930f158e3ffc55a8abf208e1a4c11789b9146e27ec5428cdb219234ec1a486f31102226c6fa8d059a0a0c1a440c5cb131626646f98fa71b620ac4440446d99f62b046ac8abb26ae04ec236926da07629aa236cac7157a2b242e38ab5261e2afc349904708da454e1178ac7157a160455a8abf146e27ec5428cdb2192454c69d83491856262c4c286f30ec20b8c170889b1bea232c9368306a6af33ec564930f157e2b042708a6b0d262a746ac8abb15822b2455f820326ae17042e385450a8e2af422080eb0fe230743bb8945067622ac5c28326a6af2b0454e820315922afc6bd80eb0a92110460e8941133628726bdcac1153a080c5648ab5170a28741a192169ab32afc5648ac11ab22a742708a6b0d26080c90a87790ee60cec3e58b851af6307422085450a9217040759217143935ee4a289411156266c1938ec51439356681d8fd9157e33ec5638ac1159218c453586930f1a2b0c8d586e91ab21484210864f1af624bc5e384411b02151455e85c10f9e37326acc6e90c6215ec2ce8abd0f9e28c468c898b0b82338c6ac4fd983de40e45648ab7157613d45608abf0c622ad47ec935726b22af42e38d9d09b62a129accab5158218c44dc8a3713f633ec3f88ac718a231f454253579d3e2a729aacfff03dd4d4e35d8770a60b072c9828f60a6a31b046c3534f84360ce29a6c4c7054a209a4efc0a31abe085c4ef534b8bda03f46ff53499a5e056c3fb853f1fb61ee25c3cabb0b822e1a031c14d00c54d1e3929342a68b1d3464c88809b630f346d8534387961ee288cc5c10a8644643db531d86b2248298ac2e3019a0c0a982c75d0ec23b3a7ecd30f19f63f62106c86904193c9e79386510c9e072c2114f219e42468a943c431250d4b0617287fd0ff220ac1e7931c9987116c661523d812648f40815273808a04bc06346438a46190c06c526d80564b02502ce451409269e19e89a69def0b749364bdf867a3bda5a0c76506dd26fe18b93048047008c98a471b8fb649ca19bc695137d04f631c871a826f1f5c5ef40df866e2d02045c0df011504ce099808a825f04bc0454109826e022a082c1050115035606a808a81b3036404540d781ae022a055c0ab01150086010813c803f007c084534187d2021299fd307159d41f607c80ff01460f9c83e8546a67b06543134c6f81c616bc637533b8f1e2ada99cc78f157549869308b36a3cf479c5415331959e13d4565532d832a1012995c6b70919426684c8ae6a64f4cbc58c531380962a7209ac135011549be218926e8a1f1d743cc850f0c9d4bfe2f48d5ea5eb03ac66752f181ca42a273ace751331346e2c08d1aa19f0b74318833f0d263aca02fc693040621bc451893d132e08f41ed88dd00be433a971c12711014b5e4458cfe9a4f0d0c6934dcb8c62080c1a1879d131626444998ce3101e28e467a8c1d07fe0ff426281991b95269e4d389eca5a34bfc7c7526986860b749344f9b9f360c1a960c56f0ada050c2058b6ca56714d492952a58a6a1eea393c07d00fe1c9a934c1d11bf5494616e81d1119a4942693c39905ba349a92ac6ab1f8d30ae61582fe9bf709fc1cc8dfaa47b117c65b506d8af639824b5c6ab08b6303c60a86890f961c5c4b549f986ba357c5aa923d13f241b291ecb5508c2357c0c8923ca0db41b42a18db4a48706445c5522581ca3e7a791cb111e462c628ffcba70d0d479e54383c91535466656e8a9b198e2d7a7e3cfc718290c2e0b0829506160eca8c7c2dd0fdb0d243f6515d87322a22862c5c71b992ece10a8bb2a13f17142b6506f95b62b2c568846f254940b6241902ca0d31dfc5955059877e3702494c92915c10f461e88aeea07f42b44785023812602443a1501f959e0f0c55d40c7818e022a796cf2d1521040656482df153501160808044a0334b5c5775017955a2b5c5898cd7160d400e1e9903e9f970b0c15a87529f8f1aac22d8b5d09b232da472ca3713f6020a209c4bf04be21fc47280830bb2104a784cad3157e38542df83891e113efe359909e9f7b2fa4475879d0ade0e04090837e9f1329ec3748a76995716b465548b586fa22d42b94f6f81c23dba726ce4d0add3e16726856c886710cc0374f4d851e0b6a4acc0e112b113be3f785b3245a1ec4277801292b30d5418746fb92b21bea06dc0db01151c4e38992ce8be317bc2f84f138ba61efa781d2f1061939de37e8e768be317c400c48b591d222d2774c4d51daf063c00c4e9d86b2) (q (ReplayFast.packedGroup 6 0x3ec67fe8d74855f19e415786749e130f349274f0786aa3e3a6bbcd770f393abe06c811a9be3114c2178ee699671bc46e68fa31e9228f2631c07f215a1a2c28d8c6b12d24da49b08e631639304e7fe8c7e944313c4757490b8b1a37c2345c07f26e109be2bd8bec80ff1e5403f927512161fc49b2868b198e09bc8bd8e130d4a1ab43bc8f8906c645f490d8efd08da335c195490b8f2a01fc60792748d171e5403f92750d4a1f9434593650f1611b49b78c6322f91a2e3ca937500ff1e541378e1322f601fc663878b14420efc8bd890b0f2a01fc66387330f1628841378e1305ca1f6c1a2868b118e229440491130d1e4b0a345c6e722f64d943f487950f124c34345878b14421f6c1a28c6b12d23fdc7e48b6f10a2304c347876f12ea25cc5f48b671b321e5c65f91dd07fd304e3f486e70ea60b2470b878b14411a2e3ed83450f6a0e742c691130f3a1a3c4c88753101e3c1a03fc90b26ca45ec3ed879504de384c1a286e7198201fc3da91130d1e13c4345935f0aa24d7446487170eaa0b247dc88c7118622945e38c551df614d49868ca7234245f2464c39d0fb62e5449f899f029a232203fc26f198245ec3ed87951c26304c4cc899f1012203c889868f196601fa345c68b1c5f17a45ae4cb380fa242c9b284f118d645ec3ed879504de384c1a28ff712d23f245b788510dce0674201906b05920b348be87551f120d7c6ec8681176901fe6598169174e01fc03b917b0fb609bc66087951c260d14609899f101e3fdc4cc880922261a3c4cb88eb114a242c9b286e709e21d5416484031c2e0ff40b88f1702da28843cb87610ade0caa659cc6b22f61f6c1378cc10f2a384c1a28c13133e203c7fb89691f922dbc44488510fee266440491130d1e265c47588a512164d943739369096a01ec345935f0aa2176c9ae819d08060ffc83582d10f2e45f4761902723422c74659930d205a15b2345c4f108b62d742f68ba70d16006264bc2d10805304e1378cc122f61f6c4b48bfd182601c40399368982709bc6608b950e2e45ec3ed8bfd12d2325c9b48db11825325e1378cc1172a1c5c8bd87951c261f6c485936518d601e415789a722fa3ca49af85511df64d748d0930c9217154c64b935f12162e9a69bc5ed1925325e2a98c139e524d7a604c79114432b0c3748abe92d31bcc3778b1c8d1b03fc19c432f865e1a322f2c5e90bda00621aec6a904361a1a195c791261909be13782898e6a25a2137cc9726e61a9c3ca826f08aa1a0c2f28733051234dc717921b08da0f841ae833285131e5475c935f24ea154c9b286a71d724d7c2788cd926c509be14486a719924dcc13780d706aa268a137cc9706561a9c6648eb926be1e549b9935b1f121b9c604833306720d74111917b076a49d400c87db26ee13c40d0847308f2044c51089750aa23b0c9ae8437018e062c097862d0c4e01bc3f4857b04de331c1648f0894431e54510857b0c4e062c0634c099d724d7c9b986a70f2a0ef47d8917b21924d943ee8c0907d2331c60c804b132e2fa49884c09974e0214343432b86564784199432b8d4e332419583390446006408480c702260364609432b86560f848ff4289992e3ae49af879526e64d6c7c486a70dce4dec2788e2f24ea30241aa917d1f6236d419c80ab04461a0400c87510eaa1fa416482db198e0a24148933702120dfa99bd17b0fb60e6499b86e9113e2b0a99bd17b07322c7450989d1149e2afc70a8f090dde09fc16f83fb113622e44628d6b266e20627d8c7951c5e49d427893730d4e1b9c7d883e126f93ec65d38fb100314df61de917b0fb645f41cc879526b63e240d0819107d2189c663857b22aa2fb449f89850d2e22bc58e8abf0d96468a604c79526f638bc93a84f1192e4dcc9ad8f890d4e1b9c19983350d020884042934118121d5492181a107c2331c1648627023215ec06b8f0921921a5c5f64e2f8fe20d74717537b9d724d7c6ac93650f2a154c93a5375975649d264bc6a726ea116422a8c96a6f332443124c9781f6325c07b53778aa64d929bac0fb0d4e2e9c34144e789ce11e29b9c6e706b2086c80d86a71b7a31dc0c68019174e0adc91d924d08d61d52702c7531c0a1d0a9b7d17b0c1213843ca9373261a3e2416f838f26b61f742c08c2b03a2456c178936ea6e7138417886090f2a1e2490d537196361ba4592536f981e1f2c3f2804aa4374d9490d8cc6a2b71d9474f84e11f121e5493a8b1b1c26456c101836322fa4db481c8cc6a6db2b4c3ca8e13149e27445098cc1134d4dae364856ca2b71e5493a915b198e1f943bb515b8f2a49d48ad868f0ef14ca6025846ca5d70b9c975445f88be11849945365a6ca2c3a9b4d367163a1bd492553678de21ba492453658dd22c4a9b1c55126b94d8637486f514ae4d14592535f95f21ba457a535d95d21ba4572535b86764d7453f935b15b54d7619d8f8926ba4d6c569535d9f120cec3748ad726b70d3c7499274a2fb45f454853598be21f229abc6a709ce1d42987c61908ca148261cc2d91d5d26ee61c8723137549b613e8330a2a70d0416e83daa2870f240214fd997923bea729c5d9079a1eea6c0c3991d0d336e2e08b5c88db11b46ac8cda977b30ac0e28bbc99b711b466d8d7b8f96303a66dc46d0d5a29ac26d8a85153a336c4dc8a3713f62ad467d8ac71a4e463c55f8ac90d3e) (ReplayFast.packedGroup 6 0x2754555918124d1376e4588be90fb60e24439856306f535462128652859b0e7c6ed8f76803b0d2416683cb0e420072686ce53104e3f6c28949cf862207b44e7830e92bb170c2e5895c8bab034c005923e8ba317442ea882a9a13496c6a887549a0b26bc1d789af03da0c4c4d781ed0b6e274c28f86649817116c5db80fd18161512660c77f153132d690b8cd698f3085401c49df98f2277a64bc58d103d12a60378ffd0c4a12a42904c7b9cb20062635c2c52245318e6a1935893d7080c82c46d39e422032345c58109f6355c3698cf68a6f24c45f4864f0a6e1e62310c4f71d3e2aa4556863320722acc54f86210d160cec1b2836314d227ac1cc8b8903a225a64c589331136341432a468b932a2aac270869314d1188654f903915661f44749836506c629a469d89ea89ef1e5403592750c421e54035927509ee331c03f915b0dd2295c50d917b18d60f24345917d24d213847c4468b8f2a01ac26d92748c431af44768e1289ef1e54035903924e901ae3ca807f22f61f6c03584f712ea2fa40318cc70f124c34345935d0b0e1882345c79500fe45ec3ed806b09ee25fc407897517d24d6c0318cc70dce25a49b284f10fd21a2c8be83991a7a15ec312862f0be2065439d8a2994521012345c68b181315ec6ba468b81ca1e540318cc712d24d943f484f100fe45ec3ed806b09ee25ec4a0880b20424d6c7c4868b215a1b9c5f6838106263c1c0e28e1319ea080c38b823d14530b243ab49698f2a01fc8bd87db00d613dc4ba8be900c6331c3c4930d0b0218863c58d9880d701ac3ca8063198e1e24986917b0d1601fc8568c6b12d21b0431093650b0215542a9935d26be37c44eb8a2906be45f460492911c2530263ed8d3d13160e641a282dd1dba2fb44678c2b01661a4414180d3149e392a514c2d7012201345da821117823dd24ebc8c11f1a420a310c6c10f2a018c66386e709e21fa46c387510be21ce400c879500c6331c3f489d680d71e540318cc70f124c348bd87db00fe1b9c1ce858d0f3a262c4c88809101e13dc360862100d613c43f48d87144217c4164932d0c5901ae8bd87db0f2a018c6638789073a4c342c6879d13162024310868b00d61a4403f84f70d8208bc4c8880f113604fc02a876526ca2cf42aa8199009a4d7467f8df1111221744d2917d14520d6470988a91dba075c06481a7178232d2514c04d1f3e2484064928e934b0d7c91246218eda01ae3ca807f22f61f6c0318cc70f120e74986858d0f3a262c40484f70d8204fc3b7833b069645f402690131f3e4d94072855526b9018e8bd87db0eca1a2c03f90ad0f2a01ac4ba897b12e62fa44a08bc700c61a3c06186c113764c347c48e53134a318a031c62126ca13c4035897f101e25cc5e3897b128225d48bd87db0d1601fc85686e70f2a018c7c4935b204228a44dd8c63079a199c5ca84030e2e3e72514c79500d625d45f4917b0fb60e743ce858d261a28a41e18c0880c718849b2901300c528a6310936500d645ec3ed87950f6a404c9ad46218d1645ec3ed806b12e62f1c9a3897517d225a42ff832b14524da2195c3cd1bd1018e345917b0fb601ac4b98bc7268e25ec4a08975129a01fc8568c6b12d2018c3488b1d149e42e43788fa31b9a34b41e6832b0fee4da47a48877097e371c602432ba2f61a2c0318691163a1f6c0358973178e25d45f48fa31c2a1e541ce879d0b1a0caa031c22f0d1645ec3ed806b12e62f1c4bd894100fe42b44dd80630d1645ec3ed806b12e62f1c9a3897f101e31ac4b48ff70f6a3f245b793691112199c64b40638c4208bc031917d00d625cc5e3917b0fb625ec4a0807f215a1a2c4dd934712d233041e68e0526d24d9452cc39d0b262fb2031c06b12e62f1c8bd87db12f6250403f90ad0d1626ec28d934712fe203c4ba8be9101231ac4b483991a7a491c02183cd26d2209c02a80628c4301ac4b98bc7101245ec345879506b20d7c7098cc122fa36ac85e406ba2f61f6c03f879509ee1b0403544f7a6b64a6a035cd0926ba15549b2917b0fb61a2c03f90ad18d61e54809876f0d22284c527806b06b20d7c709917d18fa1434301406b9a124d742aa936509e2013423d855126be3764229843f00da01ac373807f0eca1ecc8d0801722fa296408d811d1a1a18846af84f694b334249ae855126be45ec3ed807f215a1e5407f8e4f1c25005e2298457009a296408d811d01ae06840ee8c7b002d404e8bd879506760d141a58e1322fa381602692e109e2376423d841901ae03dc08d4d099a121db403f868b0d2242e45278b1d0d2a408434787b30eca1e5480987f3167a4c7437887b322f61f6c345807f18d625a437387951c2633046d588c9133e2dbc407888923c2381416483fb080640c48be51e1a2f61b9c14e82d71f960b445da83fb06be45f28d0c7510eb611e481184d70572005a809c76d0d161a4403f90210d1e404a5a9c5ed16a5404e2788609163a141c8bd87db009a11ec21784372026196c8f083592342038c06c806f04260b645da51e18cb645f458e86f100fe42e45278a1322f61f6c34590ad18d625a43ca8e1319824db463e893f1192081c96e51a19bb2013427887b322f61a2c03f8dfd032a068c662806f198249f494884d70e85404e072835f2502414a684d17b0f2a2e8419d935b06961b048be8d09009a039480992811f3e))) (q (q (ReplayFast.packedGroup 6 0x24723b4c5631c0206ac51244c98f12128c5f4838f0f3a38742648a011326127c373876b11320b7c3b48bc30b1a283c4e68db717460714141881f17323bac5888ad112ce376c12e8e009b6f0e3c5f4876917861e743c484a31c3a0d2c56847698f2a1e245f4838f0f3a128c70e8b010ed20d2c70947698f122fa41c7879d11320b7c18080c90f2a3d7497644c98f1219145f484a309922c2458087d91c2113263228be9071e13242c08e888993128c264878911322fa4498838f162a38d43cf8eff03a635043b48b470f0e36da77fcbe9071e38d43cf858b0b1a273450787890ed6253416f881f0f0e36dc31988f10ac2380412e86e09c6b191471a491d9ca20dea264c6451dfd128e25184c917d20e3c74482df071e226474a8f050f9615ec291891d0eed418e27d89669e0b128c2648eff97d2384671a899290fb0a0c8318f3a894721f42518be9071e1e543a28eff1f82384277fceff0e893a5643e84a317d20e3c74a8745161a2bbc7438eff8f9634a274ac87d09922fa41c7879503764bb4744c79f1c6b1e1c27b487d894645f2408d25f2485132644c8be90d621dcc3bc87cb067620444c944a38992128c43e888115a521f626484a30fe222647e08a6d13960cfc77f44c989462b445f487cf13261b9c71a86b11d2a2fa41c787cf0f3a15ec43e889905be132271acbe90f9e0e3c5e184a3159e2fa43e789931bbb1e3427b4c5f80fa04b243ec87d09461ecc5f4879505e20da48378bab03dd21f62518be9071e1e54998933f159e2b2c3cf8c5f094626f44ff887c98bf0e3c5f48e870f96161c5698be9071e1e7c37388990d6219840e28c5f1a8121f637486f30dea1dac4588899071e0b7c7208f610c6a192c72882611d123c12251cbe9171221f432284f70f1a128a48ec33b1bb9128e5f489c317121b9c45883c32346095c43e864509ee128c61f84e10c8a226416f82f106d212dc836916089471a943958ebd1db2342c03684a3056a138416d487d97d2270c45883c3187e051c5c4849f0dce0b7c3e884bb0ed622641c7879510fa2ee45d18301104607144ab86f70d8a13dc775891d0a0e14440f790ff213124765f48b8905be22c41e187d10976270c24f876b187e051c44c887d1772208c4ab86f71746468c36788610356075c117805b123a2f7e5f489c311620f0c61f81471712127c3e882df010223c430485630b3121f619d834910fa356c53b487d867637223b5cbe910fa296c51d876b14c64c940dd8e3514951dae51d876b147e21f452d809d11322fa43e88b8913861b9c2bd92171456148c0648bdf207628ca90bc3c30fa201d4039807100a602740278051071e26241a48a4f1746071473b8eeb2496331452051ff94c606ec525506d8c62158c4784f2f81920c140e28f2e97f715ec44c8bfa9e1f1f645e1487d8ed628fc44c8be9071e0b7c51d834b193e41b4180476b97d20e3c16f887d0f3e20347878a5b0f9a4c9427a88f10ed6293c8ff86b3149d1dae44c876b16e547fe7878a5b17d221f4406838f0f3e1b9c44c8661038a1dac6a04f0f97d221f44068f0f14961f7451d4f0f97d221f40dd8a63138628ea43ec58f149621f452d8f0f1102293a787c8991f8228ac4c48a3a90fb161c523858f149622641c782df10fa13cc2888a4306020eac1a08a3290fb21f416f838f0b0e291c2c78a4b113247fc0668301068228cc1d58f0ea3ff0b7c4788be9264a1f344c9807300e2013c45891ff109621ec09681b9144947fe16f88f100a2226442f8f3b175e28ea79dc64b1e7521f65f48587264a1f344c9876500e601c402788b111320e3c16f834d06de0c048d18c3f019a144409688f1109a21f40dc482584ba20928f0c58d17d9468675a851c9af3028c6bc8e8aa33335143cc517d8f121d141b287891b921d128bdc38917d9206e3a28a81069a2cd2261cd05103512f622484bd098615b28b2c63722b70bac4664e119c221e7459b515181fe0ce41118b530031448e8b291510665406606c852499671bbc6594f3f852a05840374daf87923bea46ec8dd0e4a0f2c6d74df18de637c42134e7f98b63f3a72ec5870ba63452275c4eb087211ea6f7cdef15bd2ef682c804a8e8b39fc79f8add19f62cdc73f8c07177a397416e874512da406460581ee977b33ec59b8b190fba3d3c55982dd177939fe6038a811646136c54d8e7f16561a4c56e905919f6448c59b8b23198e34ea7cdc1d106920e6469e8d3b1856262c37a82e305c2226c7cd8df49cff2a0459184db1536301c56e8cfb166e11bc8ad93271a4e2acc4fc8e7ea2b7136c54d8add19f62cdc1cc8c0708de2a041a48b2303a2456c5988cc7233218cc4b4515b980e33ec23784db22471e3c87d50ed9a1242f616d806d1a1542e60f1806ea0b333ec237503181ca273a78cc203067e07448678f18a02703247ae879e9f1b1c5c3414f8981b2148a429c85303393dd603684b124593d2604a80910c0d1d1644086b717ca2b7467d846f0e8a3cfe4818a9a8e8b1adc5f28b1919f61dcc19e83990e8a38b473b843b038a4cbc615474587320cf458c8cfb0d6e2cc45de932f0f3a30ac4c581c5119e18e43308b2b0e8a3bcc73f4bbd9e7e0e6419e8bbc9e430b747184e5988821502727c94920bd099e1338b5c9c9713d44b34e13959e160456d4df196ae1e621abc35721d937a656a8a1714a6) (ReplayFast.packedGroup 6 0xdec09081b90dce03246a082f1059a2ebc1a08e25153e2b2c35a86610cbe077c21a80f7018d0b3644c82df071e0c144588be9132609e41bd80af09761e740a88d410302128c59a83d30786034c41b88ad06de0d42059c89905be0e3c1828be90f3a05444c9876b1162144405982cd04f212ec1bd81750ac639c2166c0b30a22054424f802b1e9506e644c82df071e0c145f4879d02a200ac0dc85110166034c5f4838f0f3a264c24f81810ed622c416f88351076211c4018f6704f212ec591837b07ae158c09641b985be23c45f4899309ee1b1444c838f060a1e740a8849f005635040c084a30ed622c417882cd163e284c5918b99225609e425d8e2517ce0dec58d80af0c7a18ec3ff8801109a20ec43f81b90bab3a1c06942cd97d20e3c3ce81511326127c015876b11620b7c7b38f611006208c426883b10fe1754130858705991cfe3048f62859b2fa4088838f0f3a264c45882df0a220334478812d02ea0b320dcc3d507ae06e495a42cda34630fc62f81b884572fa41c7879d0b1a264c24f876b11620b7c3b4822a85373d048d1422b90fa23c20d7c76b17d20e3c4c9879d0b1a4b2424f876b11620e3c16f829b0ed223c20c0cbe90456264c37384c90f12128c16f873f03021e1c27b8b2d0de206bc4b6891d0e660b324b6cbe9071e08ac3ce8789094606045fd8bce923b1e240b98a7d1f5e0b367e18bc2835f128c3b588b111320e3c16f8aaf022a0efc0e291a3187e3bac12e896c83031cfc0c08be9071e08ac3ce8993093e13243f4876b1162226416f834b175e23c45dc83011ad60b345b981af103e2e6436289670c7e1b3c27b837506f60ef41df80af0ffa285c4fb87330d3a318a39fc18117d20e3c115879d1326127c3c4876b05be26f44ff8acf11e20a6c3c38ad685371904378891c83032fa41c7822b0f3a15ec26487e90f1222c416f829b159e13ec2b18acd06ee17ac5ed83bd238e18a41c584e9030247aa14dcbe9071e08ac3ce8993093e1324304878909461dac458889905be0a6c5e7834b175e2ee41808d6b050614447b1881f14061da214dcbe9071e08ac3ce857b09921fa4283829b0bd62f6c314810b0a450a6e26486090f12128c39f8be9071e1e744c9849f0ed622c444c82df06962ebc5dc8d6b05063d8c40f84fb140e1da2115c4c90f12128c5f4838f04561b9c3cf857b053638d427d8d891d123d5a5b6c26d143d1cfe58484fb15f50fa6572858716050a6e16f822b0e7e23c43ed84a305360fa251ac63115e90fa656a86390c62376c37e8ad2853708ac39f87db0992226414d85ef0be228d426487e905be08ac39f87db17d20e3c373879f07d203bc3538c62946b28d4921869d14da47a4569429b89920b7c1158be9071e1b9c3cf83e90e7e1f6c3f487c90f0e03bc45883bd187e051c3c484a31c6a26f46ed858b05351cfe16f84a309922fa41c786e70f3e0fa42bd87e90f121dac4588a1f13ba2c245e7858b0b1a36246db873f01224d641de8787234630fc596825d04b204a47508b6c9b6f2c9c5e18b2d11e21bf43188b1e8e7f1e242518b0909921fa4458873f012a12d49ac8787077a2cb48d182591b6d1cfe26487e90946006451a8a7d0e7e323c5c58683261e1f2239fc7b3094624c4347869d163e06a439f4d898fd217ac63f43e98af61fa439687330e721cec3a385f1003218ac0cf87a1207d08ae264878909460b7c708822b0e660fa477f8bc287d308ac6c483e909923bfe39d85f10e72420a6c4c22b0e6638443ca82df12ce416a1f4c7db0f12128c7ab422b9c2213243c484a305be08ac6c483e907163bfc5e18f0512ce3d5e71a84fb15993c163ca905a97872f0c5844eff8fb62f0c71a43e989921e24251876b11620b7c1de83e707d2468c61f801904b6097425a8e35024e04a47e187951d422d6c3ed905b20c62b325adca1f13ba2d6a71acb090fb62b3a6c4c22b09921fa435387510d0a318c274934085371dac45883bd07ce0fa48d18c3f0032096c12c8127096a2dbc6db8b5904db1f6c4ff422b9c221b1426487e90f122fa41c7836904560e2c71a8d890d3a1aa427b829b0f3e15ec2c38eff04da11c41f5426d89920e2c77f84a311320e3c16f82f109d23d5c59f8ba306020324293826c9dff1324752c18d17b5362626485eb07161fa43a98c7124ba362400c4e359c2222c4264822b07160ef48d1825904ba30fc3c484a30ed60e3c16f82bd12db25344588a1f13ba2c245578b271d42049c0948e5125821bbc09e42bd8fb603ba115ce110d8a128c44c82df0456259c15e903f1c6a2c9a15ece1109460b7c11588f10c661b1426487e90f1222645f4838f05e20ed434e84f7163e2c0c895879f060215ec2c380c9207908ae26487e90f1208ac15e83b589e21d4215ec4a311321a74354829b09f62bec53891e915e90a6e2518899161229cc8f48b0284571ecc4b68e110d8a13243f484a3116222645f4838f0f2a0b7c1788369076a2cfc5d18301038a032475287c9077a468c61f82570242148c2bd8ffd0f3e47ec14d82bd09ee063416c8665086a08ac0e180c69d4b1ecc4b687e90be2148c30c8ea51ff93a263ed8afa9c6b2aac1a08ba3038a1acc3304e1189461e1c6edcb2d0fb62b5a6dbc4a313ba287c3b588b1234630fc12d812525c51326251912509912f0e57d9063164d24764588ea10d9e)) (q (ReplayFast.packedGroup 6 0x8960fb8a2f0ed201c4039805100ea013c02981f31482027c04d88c7118621c45e382250d1e1a4c5278be514c612ec61a81c51466080c11d44bb80e201cc0288075009e014c0f98a411cee492c61a8c69146508964388a2f00e201cc0288075009e014c0f98a41013e026c12082030c0a28ca0fbc76900e201cc0288075009e014c0f98a41045e0bc41a48399248e231c43881f724921a4c75d41f787320d243b49247118a2fa43ca81f31a7a15ec6038b4503de4bb20f9c22503e6296c0fb81c50e7e0144029807100e601d402792490d2e0c6c25d41f383e60144029807100e601d40278225249633ec52f936719f6297c9338a3b103628ba112c22f03ee17544568a5b0d42382c3448ba70e6e08944878a43112a175411781f7115a1a843448e0b174e1cdc112890f148613f452d490f820e1522456c6a1175641ec5258a3f0a9e3f1c52145d588b6290c2ea8a5b1756292c83d854f147d17562ea845b1486225673287a10aa631bc52545d588b63cca0fbc05100ea014c039804f00e207cc92581f7145e175452d889514be243c4568a4e921f0d340e88697043e305c78848ad8baa296c34e8663087628fc2aa8a4b0aa2290c3a2d34b0e8922560fb8a2f0baa296c1a6805100ea014c039804f00e207cc746924903a21a5c788886f0f0a014403a805300e6013c038924b0c6624c43298421113228dc16f8ecf060633cc51f45d58baa21f667d8a5e8bab07cc0fb8a2f00a201d40298073009e01c492585d51476206e1cc83490d3e1da63ee87d123fd1a7e4db92468bab01d4039807100a6013c37393670d3e19820fbc1f724ce296a0fbc1f706370d3c51d41f780a201d40298073009e01c40f9924b013e026c2ea873f03ee297c3b492490d2e18cc761897512f625fc405880f048207e41b78a43013e027407280a3147e28cc2aa8a4b170e291c27a88f106361dae2018a3a8ed31a8407087131b7d07de2ea873f06de290c0f980e5147e15545258b872696291c2c381f70e8b2e9c77941f780a201d40298073009e01c40fb92488bab175439fc63b14be28ec3ea864b8efe298a31dc7db1475175604f85d50d1e1a5c5278e6b0cc23efc1aa86e70e0e445451d8a3314be244451b45d586260e0451d8c01248d07de27b8697233107ce0f98a5b03ee293c37e8edb1a6a3cca27ec551147d12ee27e876e83ef027c51d81f314b60d3c04d86970d4e1e040fb84bb0be907ce93381f283ef297c51d87db0fba296c5d58a4a83e707cc0fb8ef1149d16663c58a62894b0d343e68ec283ef28bc3c08a5f03ee07e4252886f0ed61e3c51b44a583a2027c04d823b069228ea0fbc6a71d7907ce353822f130212940f981f7037a01b414b872b1a161a1a288c6fd083a0432252c22f13021a9c08686a70cba1076395878d0dca129420e8ed889fb2efc78844bb92f6202c12084a383f23af21b7c55101ca28fa1a8ca0b0392281a182cb3721ee4a2a166c0b3069a243a14dc08b0a4508ae115858d0b16208a115c79d0f320e743798822837301bc7fe8c02835f2bbc87e817589c21d120a3c78f170902f63d0870b226502ce25182f10f2a06040a38b35017a2dd43048899071e0b7c40d830101662a040e38ed123d2289c016876b17d2422c56e89930f3a127c0a888031732246c0d781750b3218fc44a40bd8302128c0a38b3505e208bc0dc80bd211643c416640bd837208bc0c084a3028e2cd4059802d0ed622c45f4838f0f2a0b7c58c90b51e1e264c3ce8283093e200c43e884d11e212ec05e800b035643820dcc1810946422c0c0814709462cd444c8be9071e0bc43ce90f11ad5051e0c084a317d2422c0dc822f028e044411541b985362fa41c784a30302422c3ce889905e233e4712808103720c120a3c29b17d20e3c251818121161e744c986e7016622c444c82df06d208bc1158593028e35ac2c68377144a0cec59f834b159e0ef40d58acb13fe2b447458acd06a20dbc70a422b97d2128c0c0908b13260e3c3ce849f01660a0c016876b11620b7c401887d109a23c425d83d7078627fc11580bd00164ada25dcbe9071e1e7405988b1234630fc0d5856301790a6e5f484a30302422c4c9838f0f3a127c0598283005a1dac45882df143e2b641e191a3187e06ac0a3882310061fdc4ab891b053623c42b18e57017a08bc5ef429b8506192c36786f682eb02cc0168be913260e3c3ce849f05061dac3fb818109461e5416f82f1035e23c45ba8e570e7d02f60598be913260a0c1c7879d093e1dac016882310fe207c42f8803109a22c416f81d71952098405e812d00fa05d414d436f9e5e3c321a8c283005a22c45f48ca90c960984478887f09fe13f440043059ad60b3616f876b016600b45f4838f0f3a264c24f887d11e20a0c3048899060214447b1822b1d2e280a0dcc0b317d21f344c98283071e1e7424f802d0ed622c444c82df23d22d041a68c3f060235ac5cc82cd0a2206e2115c0b317d2264c141838f0f3a127c016876b0456325a13cc75109b21892059c1810946422c05941b98ac63d8a059c89905be0e3c182802b0ed622c45f489930f3a127c0a881b90c8a02cc13c88031732213441d88f10d9e0dd41bd8175015e175409642cd97d2264c25188b105be23c41b786cf234509e644c82df071e0c145f4879d0a2e226416f838f060a22c45f4899304f2) (ReplayFast.packedGroup 6 0x33ec50f426d8f02288a0c0c18101ce282c27d803f007a01041368a270ba61f342a08a23120a0c6e3c08941180a286a136c4bb04da06060738a0b09f60304295803d00824ab45018553141e060449e8943128224c4469897b0a82174c513831b142618c4194901508422f2c5118be90ede0cec3cd88f107020bcc7c789f286530ca425dc77f14450ca6373806b0e5a13c43f48750863703042464181818200fc0208c1d091a284a073c0e7143e060411dc553141d06060c0822d8f06288a0c0c0e7143e06040fbc551140506062ce80e7143e1e2451387cd007e01042828a131b3e35d44ff8157869627ca073c0c117521e2451380c1141e039c629899911da27dc62b89fe81cf1e245138a0f0b96030401e80410a821d8447689f7144e00fc01e89ff20b231541e483288183030435e8a1e818727bc84b89fe81831a3c334803f007a01043b280c3141613ec06085510aa6280c50786b3142630744a1894111a625ec2a085c113c61b045118b6d2215030633487650186282c27d868f007e00f402085510aa6280c50786b3142630744a1894111a625ec2a085c1202227bc4f18a2313fe2db42fa409d813a281c2a885531406283c04fc0bd1cc90276350845b182a11cc2678cb681370b9c868408f8816235c471842b0dd2122203ac6a7191d01ce0c087db118a25d43b791bb0d1e0b243ac4071919a30a2029ccfb1611013e460908480430084515804f14b60d940278a5b004237245154051867a3bda027c05100a601c40398075009e027492480c10d22294c0478a4b0aa6290c22d868f1849023e51d81f714be0304278868f011e28cc04d809f0fb6039c0ab8a630fd21e2c3a88a370dce24420abc1f714be1f6c028805300e201cc03a804f013a4924060869114a6055c0fc808f1466026c11d83c9118e230c4528bc7064e315407585c10a6a37fc52141f78f0a28ec0ab81f9011e28cc04d8a370efe364c53188a50faa231c11d40e780a2014c038807300ea013c04e924901821a4452987170e66298c3ea831a81831cfc028805300e201cc03a804f013a492404d876f12ea25cc4988be916ce0304925863301ce1e443c28a4714be01ac6b3864f1f9e15ec2108521147d039e028805300e201cc03a804f013a4924925863317d2055c0fc808f1466026c51b82e5148a0c944788a63264a03ac27d8a4317b61dfc525803114bd030604d876f12e62d9c0ab81f9011e28cc3c78787146e2914531409d811e28cc04d80211456027c0fb8a3f14761cfc04e86e70e0e1c243d08a5f0d3e24441cc8a37145e07ac0739114813b1cfc51d84fd004228ac35a815703f2023c519809b013e027425d8a63045a0ef420188c7114a364c06044bb8e7e28ec0108a2b0d6a1664966422d8fd23f2c9ac8733097608b22eac7470c5d07de39f84fd004228ac35a807500e601c4029804f00a215445218dd908b607dc520459982ae07e40478a3304760f248cf88c689fb292c0108a2b0d6a15542468a3e897706f4330423b811e28cc04d809f013a0f242014157804228ac11d8a530d5e32ec531815714762f6418d441181d637fa18dc08f1466026c1e48ff71cf61ee20abc23b14a6055c65d8a6284771cfc0108a2b0d8207dc525831b147607dc525823b14c6023c519809b013e02744bf880f08060efc060431b813615543b78a3f0d221234527423b811e28cc04d83c91fee230c5e38cd71b56291c3c68a5683ef008451586c11476023c519809b09e208ec52f81f714c60f247fb88c3178e36ac3c08a5683ef28ec0108a2b0d8213c40fb823b81360084515823b118e231446188a510122fa45e3876f0636298c3f48d870f1617c451b862506df15ec439431b8d22293c0478a33004228ac1e48dab172a295c33786fd13da4b3211dc08f1466026c04f809d0806385c1e48599146d07ce7fe8b4482af1f5451d408f8e7e28ec0ab8a2f013607cc4bf880f248e023c1c1841114bd07ce0108a2b06b2026c3b7868f03e64b7c52941f38d1e0084515823b148601342a88a3f03e61a446248a4e847707cc51d809b004228ac07f8b531abe17042f585e914c600643ea9075077a39b47fb41f3804228ac5258553263a290a0f3c3532111055e0108a2b02ae290c2a985511496404451f4157804228ac1a989df1241026e0108a2b0676026c5258a3b068a28cc2a989211485026e19d8021145628ec1a2834b146628bc4ef8a430aa20dbc51f8a0903ce414a010c02114b60c6c038807300a201d4027805303e6290404f802114b61a540ab823b14be2e844bf880f0f9a02743b5807100e6014403a804f00a607cc520809f0136008452d869502ae08ec52f8ba112f6202c1208203146607e44bf880f0f9a28ec1de808f145e0d54198423b82ae008452d807100e6014403a804f00a607cc52087850f0228dc925871914761f546968bc900e201cc0288075009e014c0f98a410042296c112c6950edd07de3bf8a5e82af055c3258a5e82af008452d863b0042296c038807300a201d4027805303e6290434a815706361dba0abc02114b60c6c4bf880f14c628ec923838901831e2c51b4021804221f2047c399248d008651d802106763a4a010c1f7145e1da40f9822f044a491c7fb838107120ef451b802114660f242cc4021997a023c7af8bf5037a089c6c680c105760dfc3c881570041)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf401f8d6f13f62e8406040df800e00fc01d8041101625046028c1d0cf6286c50987170dfa1d5c3a882c90d6a27bc1a3824081831e1451140a9800a281c01f80a90182283c3e985551406357c5aa843b0b82114c5a7901913e62e6c040848d13f61a3c3c78d13143503060028a0701fe001c63a80c1003206842f68bdc8183001450380a901be055c03d8ec90181055e3478695252227ba060c007007e344c6aa8a1b0e2e13c43598f868153284c0028a0701520cec6af8b5508ae3a2c0c880c081bf0cec0028a0701fe001c63a80df034217b408e862d08d6152a06fc005140e03fc00c80c101f2037a060c08513fe028c0ab40a9808200fc6cf807b8faa27fa03cc7091bf1001e0fb89f30182287c3e5803f008227fc0038a2300f627dc1a28d9f142602a4347869513de1c1c3f781eb112601e2054c9ff0182287c03d89f7068a0ca203dc00714461f8c0038a23030203045138a1f00f627bc34a8007144627fc3e5804107864444766407b83ee27cc03d8a13000e288c0f587a721cd01ee0028a07000e288c4ff81f713e6030450f87cb007e01046cf833b069e27bc4ef831500f3283c2aa8a02800f27fc0fb89f30182287c3e58005140e00fc0208007140601ec6cf833b069e0d144f789f713be01e203dc79513fe07dc4f980c1143e001450383b5000e280c03d802103ee27cc509835113ee001c50180c1143e1e544ff87cb007e00ec4d08041144e1fcc282876f12ea25ec47c8be910162504697851b180a1d7450d86fd0f1a313450589ef0b0e3a1c7e7823f01520e045cc81c506261274672450583ee27cc0028a070182287c34a89ef09270d4c4ef43518182287c0fb89f306521a3c34a927b13dd0ca60608a1f0f9600fc01e876f03b325ec4b9894116ce401c28d407b8182287c3f480798aaa283a003c0c10f2a27fc0fb89f3000a281c249800680ef3fcc65f83c913f61e2c51340078182287c020803f0f96367c509832912f625044058351116607dc4f9807b00f200ec003807714aa27bc34a8241047e146c167875f0c72076450d885b10c21e1c3c7887711ca289c7a083c307120dd2249c9ff143e0ed619d834f068a27bc4fb89df01f2357c3e187f286a3030450f803f0082338c404835114261a4460e435183ee27cc0608a1f06520d3c1a289ef13ee07ac97843298182287c3e5876f04db1a3c24641f78182287c0fb8a270f12282c3f487e3141e27fc51185810696327c4c5880904d907de0fb89fe86371aec246426d808200fc0608a1f0f9608ee6cf8a130ede1554347848d140507de0608a1f0f960014503803f00820d2c0fb8a0f04761fbc1368a1b180a1c644a0897b13361dbc3dc8695077a402c4f7426d8182287c1a58a2304da25d4059878f13f509b6020803f0182287c3e58d9f14261bf40028a070ede1a3c34a810d0cc227bc0ef84f1086241340828b5318ea006211dc1f7141e010401f80c1143e1f2c1a58d9f142627dc3f588a3114e22ac44c894112fe30148898a1b0d1e1bf43f786611446071445441f7808200fc0608a1f06961ecc30487f303ee1fac18d88a683ef1ecc06086090fe63b343e58005140e00fc0208c051282266c7648dcc83031e144fd40c183021f940608a1313fe289c01f803b008207dc60e894510ea22ac84b898713de40ec4fb41f78d2613844f741818fca289c0608a130f9600fc02089f30fe227fc50781810e32286c0fb8c1d0d262ffc4f741f7944e19a401f803d128a2504455899b0f1e27ec09b8d6f141627dc90a8c34830318c401f80410cfa25044cd8d2d0f6e11b42e381f68183060406086b90f9633ec3d9803f00821ac45d4804b08da08ec602878f143508ee3588ba9141e27cc4ff8a23127a2fa46cb858103ef1e4450540c1818206063f28a26818303043f88a0e818319a406093551415039e3c7846c818300fc01e86b10ef230d419d89f713fe0f2465a4005800a289c07387e501ce03043b940e7800a289c0c080e7141613ec01e8041143e1a44509823b04da1c2c0fb85410aa615442e08a0f1826280a0fbc181143e1a445098005144e1a544f781f7144609b43848901065227cc059878b13f50ca60f5835f1cb508ee3f4823a84db06043488a130d2a27bc06085511406224c21d81e90aa6283c4fe8cb083ef001401bc77f144d002644981e9135d00160c080e7141613ec01f803d0082174c2a089051282301450d8005143e1a4450986fd1a6a07da002c041007e039c50584fb007a174c2a089051282301448088eb17d201ec0048007000a268401b8a0f19f6288c3e785810ada15bc1368dd50f3a1bd43798145092509b60738a0b09f600f402085d30a8224144a08037141e33ec511803f180a24044758be9134213f201bc041007e039c50584fb007a174c2a089051282301450d80370cfa0ca41364037808200fc0738a0b09f600f42e98541120a25046028a1b0302030438b803714261a4c7e089ee806f1fc437e8e2d1cee1e3c01b43298082039c50584fb007a174c2a08c5313320604295866b06a21f444ff418181ce282c27d80c1007e00f44d080410302287c1948a23099e1504480890517d223ac4a08c1d0cf219ec50986390e2e286c37e8787144e13f450787f1076913f601087cf0b0237543ce856d0ade0a1424c81451731133e2e985c302ea06ec50743298302) (q (ReplayFast.packedGroup 6 0x1401086028c1b0014010860c8fdb001401087ec904f008497e42f78042001417b4823800a008478b48218042430a40fc021259103b601080ec903b0014701481b800a390a401c0211d7d2006010800518f91ffe002802116f51ff600290868ff3008445e47f7800a00848b347f5800a008447747eb80420014491453f800a008429f47e1804200146214065804201923d3c021000a32721e7c021000a0f3a3bdc0050042394213fc021000a09fa3b5c0051f411da600280211fb51d1e00280211a051cfe002802117191cb60028e008dcb001464a4027800a008401346ab804228b234fc00500422992344c02114b919ee0028f1e8c97001472b463b804200145024601800a008463645f98042001473445e980423d8a2ccc005004238ca2a5c0051001004600280108a3700143ff4505800a1fe2267c021000a39f225dc00500423a0a253c0050ff911ae00287f488c300140108b5888bf0014010882a88bb00840028826876b0014010883086b70014010882081070014010808286a3008440143478042208a02dc02100b50cbe010881e865300845b7432580421fda177c021000a207213ec0050042326a13bcad112ba2b32120c4d90c0d08ee0108005138a2a2c5388acd15fa463c551422d804200145488aa9244627445698a770fda2c820fbca9314f237a459441dd800a0bba04ecb1f15d62c9c31884f50139060637284a71a15055e5a5917a81bb1a9c66140c38fb6451205acaa7153e1f7467d8ab0813b2b1456c8a7d24622aba03bd0c1158901ce8128b2a80a32cd45628b27163e2abc318886a809f4564562404183160dfa01fd04900dd00f6010800511620b945b08a1507a6184c7d983db098e38cc04180b9016a21fc4788dbb06fa09dc79a403b8eca3b0c59e4005800a27fa01bc6011ae9001e06e812f02cd00160278041000e287c0028a17006e288c5b68051115625fc2fa8a130876027201bc007143e00ec4fb803f007a00dc020804f000e287c455897f0efe289c3ea85f5184e284a01bcff3079200da027c04f13dd01460038a1f007627dc1a2803f007a01da027c041009e27cc0289011141d01460028a1703020304503404f800e287c01d89f7068a001450b87eb114a2664354804f144e1f540288c2508be32042a34051807627dc1e48007143e1f541a287eb114a26645b38a070aa63bec028822d1415013e0038a1f007627dc1a28005142e1ccc0618219009e281c2a98a0f0efe1e2c3f4935909e2288c4fd83bd00e5030e00287e7142d00ee0ab8a27000a285c0208007143e00ec19d834f069627bc4f9821b25e22f44838904f03ba006407b80c308b900ee0ab8a27000a285c02080070efe288c5b6907b007627bc0ecc21b06b21abc4a4833082af001c50f815713de0d3c3ea8005142e010483d803b8082001c50f803f0076284c761869712f6202c770823f13e607149784181800e3cf20abc005142e086c357815708b20d6413e912282af001450b86af16a105362f68ba68083001450b804113de280c0038a1f01824ab2020ca03000e287c0028a1700821a5c50985550aa2283c3a28a0680f72e9c82b40419406001c50f92ad000e287c0028a1700820d1c75c89f6808301045138007143e053403d876e829b01045138a03000e287c0028a17007e00ec4ba897b17d2202c11f81c5029a27dc0ab89f31dc227fc3ea8e8d1446276c6c08a0f0756282a0abc9ff0082289c0ab89fb12e62f1c0028a17000e287c1e187d50f721c5c7944157829a27dc4b98bc70082289c07c8005142e001c50f83bd07be0f844ff80190faa11845d3832f186615320a6c03f12e62d9c0208a27007a060419340418082281c0028495142d030e00286a9142d030635780a988b63092020ca03000e154450f4007815223fc0038a07007a01040608a270f12282c27d84cf0a8103060028a17132a0cec6038a0f015223fc5b386ab000e281c01f803d0082172c2a08761064a23b44fb40a993fe26140038a07000a285c01f803d015227dc6038a0f24ce27cc16e833d064a22944cc8c0f0182315c51340c18f121f845058a230b02365a028c0210fa20f2450388971186261401e89a125f6270c5c482dd067a0e6402885d3029a3f2424f83010a2e3d8a054c0051ab2285a003c00524aa285a002c005000e3b2c0028007015218c46088a12815300fc01d851b128a21d40548a130182030c060851b128a22ac00280070ef60cec1ad87ea818327cc0038c51000902a600280071821001650f80a9144e001450389ff01820d141a789f713de3f0c98e40c193fe287c0548a27007e01040ab8a0f0fbe367c50981d912f6250406089f703ee27bc34a851b0c721e1c50d41f7800a4c7450340c192e62d9c334803f007a0c5c060868f0d2a333c4f789f3009a4ac20ecc041007e1f7c11d415793fe287c0028a070152289c00385eb1f861e2c4fb89fb077e12ec01e803f064e229446388a317d227fc5b68873071215ec7ef83fe81bf17e48cb40c1807e00f40ec40a9815227dc0608a0f02ae1f4c01f80411b3e284c2aa89171405030605489f7000e19a401f803d008213c4060868f0d2a1a444f78a13009a037c0c08327114e22944a08999180a286c37e87810ea2429c5114181879227fa06fc9f706760d049a989f28183037c453897b0182055e1a289fe8183) (ReplayFast.packedGroup 6 0x24c432981c509c6148c17e857b02f207e494a82d9135e2fb457e417986821a443b7897316ce25ec4a082dd0cf22f141908ccf1bda13140bc80cb1086117a0bfd05d0a4615ec2178437154605fc03789af02be2bf494c80eb159a35b457f871b0fcd05fe357804d085e2a8c48b82f1102a2b3416c824f038a0a5c14581db201a21bc38b8733174e2bfc6b083c9022e1ee40c1817f13320dfc44d8baf157121be3aa84650d0d2056217871b84320854357804d09ce00646b0811702fe031a271caa309c62bdc16e83410d820134217843720ba1c6c03788150a4631e406c4815886e2a8c16e834120ba1c6c03782d909c62bdc57989170d8210bc40a870f226a2bc4566886f0602225c5e38cd715fe1f8e3f18bf090df0e0c53144e788b2139a40ac57b05ba2bf451991a5071e4c8a38dc0e30a4615ec2db8afd234a0e6456644e385ba0d0448b86c1086e2bd4348905d102a01bc07185230b6e2bf438d8acc847f2a8c16e8341122e2bd429280c909c6013429089fd047e3b9c23d84ab00de417440a869115ee115463c9018902b0b64026834105ba1dbc5c1897512e622645b38303038a093c56681f90732261c57e877f15fd138e579876514e21a5c0e88303113225d43b784e3257d08fe29280c915460b741a0891715ea1a3c36086a714e22bdc4b6820303a2433c78c8b9f10de228c49e8de1047e2de46678cf5005205e42628814899705fc0c3811c82371d9459c811b02ca27c448b8a7115e6138c2654a638f0a2ae2271c77f0f0a2bfc67c8ab889972bd434b834d15fa4824166876f157225d449881a908ef1e3c57c425387320c1c7bb80c90ca610848e441659aea0d5481880e51f1e42a44d1852502ca078421b806e82371b0412987651672046c12842538eca2ce4071905114b90946026835901ee006410b825100de10dc23d84ab0a41046e3b2804d06b22ce48fb80fb269e388c08d8af7091a07e410980e515ea0364566905d13e210bc1a58f9508ed03de026835909c601bc265842f04a2084c07b8eae84a30944147825289c710dc271847a94bf1a4457a4a5d86b237f252dc55115e1292e5848acf1c6a25a63ea8b0b12271dfc586487d8d823812358c6a70e6601d483240e789c229cc43e8a8d159e0d2443e8a8d19f62c2c07380530f66138453986b116061e1c5d88b0713962f340d4487d80a61f9462840e78d6213840298a7316061f943498eb080a7039c236817509c229cc3588b030eca27240298b0b159e407c43e8a8d03a20b7c1a4889490fb01844898b0081cf1e3c5678969151a2c1c5258b0b00c22c040ba87d101ce21f24b4ca4b0d624c345838b0b00c22c040ba84e114e62c0c4b481a9126a26345c48ace92d3138453986b116061a4c43ecbab16090186304817509c21d940298b0b0f9e018423684db00950d5e3e791ae80c305d43b2805316161f3c3588b0300c22b842708a73159e0d5c54681d106920e643c78b07261a18cc4b48ca886af2b3c0ba876500a62c2c3e79267160a294c073c4e114e61ac4581871906ae1bfc55240618eca014c0ba8b0b0f9e141c30492ed1d3e2a943588b0309c229cc4e48acf2612224c5469267160a18c434986ff00c21c6443e8b070712039a40ac81508bd295e7fc87b88d632b3c60882cb0fca05d2165cc110f9627245258b0b0d7229cc3588a5b14ae0b2c5468a5d11da2a9252ecefd115a1ee40fc87171f99295e35886b914e6292c5858b05189e23b452b8a8c94b723b49844a5793922a9498482031159294e3c78b06949f1ecc5d84a4b8eca014a523c45f10ce082a521c1a11ac2045a520c8d3064928fe38687b09477096c12c88e4946f016c46c49d391c20c92004c6bb25b6274c0044a35840628b2143c45d050d28ce0369320945f09743bd4a2d99ae33bc7d5432d865a031a515c069257a0a3c1344a279782045a4e7c0e506aa273a511c353201119de1f38676943f208c1ff4a1b81d6184a50bcc71174e350c00c419b83362a6a509c0e302cd01e60f5835300f23ab2507c34105ba1c8c392898b130a22944048bc70ede454c337866b0aa6117c66788cf108602e40794a0b93ca275438c89d8940f126c5014a058502280e0a985e893ff40848cc436789ee1e62124c119022e09241b349fb966a2c8c5e28b2a93ef2ccc6548b1e92ab03fc93c895493e701dc46649ef8de21bbc19249db962a2bec78a85c30f122c224dbcc5911c9269e2ba85710e5a160c19749a1a19e228a4cac4a708bd264e1cb8b4892db28d457b4827922a262c4cc856f0ada28544134963867a09fc45287fe92c311ac192495d88ba0c921f4c195080508ae1f4822c83ef07dc58d409b938a2bf43018a8a800b001404d4021804208aa4abc02116b5250e0108b989247001401091428ba3001401085d092430084659491d800a00847f2490f800a00846864905804200147cd48ef800a008496048e58042001481648d78042001479348d3804200149a6405f800a017a1eec00500420f72460c021000a4d1245ec021000a49a2456c0050042269a44ac021000a37ea449c0050042463a43ec021000a372a43ac00500424d22209c0050042104a1c2c0210709108e0108005084521c6010896290330084002881890b700840028c2c906300140108960809300840028048808700840028042905700140108f988c07))) (q (q (ReplayFast.packedGroup 6 0x48cc53a89eb016901ae00489da807725d44b98ce116ce03b201ccb5d08b617dc5f940118af61052004c76502ca27c4004834d0236154c59c8039085e099469a8b0f03a200ec29280c9002224e45ea871a802300243b2816513e2046c2a98b3904ca34d458781d10d2e00e420389cd167601ac3af8891002101ae08d85530eca05944f8800900722ce41328d35161e10bc01d8525019214840e8834d0606225c12a8ec680231d7c17082e30ca6004469f403b80121d940b289f10236154c59c82651a6a2c3c0e88697069a273459d90b700d60bf401d897512f624c45f488991016094c7b38fd300e20e84821879c80e30d1c194817880d72c3c4e68765162601ac03842658eca2ce401c842f13fa1b9c004876502ca27c408d8553139a2cec3d0861f07c62c3c58990b700e318cc5268313051646da01cc0090eca05944f8811b0aa6273459d8b39007201c426590b704ca12c43d0861f161e0c4c58944b1899612c4373857b069a01a407184e3157a0e3c3cf898b11360bfc4e581c5161e10ec5b144e398ca1e3c38a42658eca2ce401c8071099615ec0b2811b0aa646dc132843b23e9132e2db83e280e300e42bd876502ca046c2a98b3900e246dc69a878504cb00243b2816513e2046c2a98b0f03a21a5c1a689cd216e0a2c5f6919900760e841cf83990de625ec1a38329101605e644788131d5501c601c80090eca05944f8811b0aa6273459d8b3904ca05e45898071216e0c4c69a8b0e862718cc10f892f127223345ea84ff062501c62d38b0109f61494210843b161e1a5c0e8863300e105e63c080090eca05944f8811b0aa62ce40bc90b68627074434b834d06060bfc0a7839f0732034c41a883b0ed6223440b835100521bcc1218c170ca105e61a68d35161e0c4c4e5817886271d9444c897506263b0a132c0390eca05944f88009069a046c2a98b390192038c9498b0f03a211dc181889d112e24d4271825580121a5c3b2816513e2046c2a98b39035218cc85b85a704a900e63b281650236154c59c826501b200e426591b70f0a0a2a265c0090eca05944f8811b0aa62ce413280e301b24a4c58781d100721d9c064834d0606227449a84cb09c70c4c58944cb80121d940b289f103a22ce43198e790ca500e63b28b3901c60324004816513e2046c2a98039154e0b7423b9293161d11de1a681d117a63b0a01cc76502ca27c4004834d0236154c117847716221a543b789750192132c3c48b0109f6138c8db8abd12ce2e0c1c780391625138e3c584cb8eca05944f88009069a046c2a9822f08ee2c4434a876f12e62f1c4bd89411cce012c55e84cb077a043c0fc8cb925c9132e7d192e488ef0884087901b197646547f143138f020bf63c390b485171e2c85a42658eca148c59c4255919a13ec58042138d8213b423d40398f0242da004c11b0aa61d9459c8a75001214843b28b39007210dc03780e30236154c53a80090a4500e63b28b390236154c53a8009168a01340b289f104aa42dc2918521084210bc06c81db00721e343c7878704ca2af473390b51c42070c0598213132e343a01ccb0f14ea2c4c035863305fa0a2c01c42fd83f208541098b11154e1a4480a82dd068214f2145c6c114e909563c1876500122ce407a811b0aa62d14587816516022b443c0877f0f0a2c4c73391b7157a18cc0d2c3c319d500263b280f50236154c3b28b39034a0d6455382550516169c58084fb00122c3c0b289f105ba2b4417e88cd12e6444c347869116220b6438787e31cce38846ce428b8236154c568857b0eca05944f890b71466449c3c48c9f1cce26141e48d6d178e4a9212ac76502ca27c408d8553034a0d6455382dd15a20cec2bd8b390b4a26bc58090b7224e13ec1cc8c9f17da30ac4c5868f119e19242468b0e834b1d9459c83130af601340b289f10236154c568834b1f3e032428f84770cf204740d2818309961b0412a8ee7038a07a414581db052a138c587837f203242dc8db8abd08aa1dfc1c18b1123361a445c146798eca013459c83131f3e147c23b80c90236154c568857b0cf2095636082d904a919e6075876502ca27c41a5811b0aa6071427190b70cf21c6e1818785236d19e63c18b0109f6225c47f86c10efe3b9c7108e5889c70d2c1cc9219193d11de3b2816513e2046c2a98ad1069615ec59c89af00de42dc89384ab073234445f6431381c6057c6fe41658236154c3b28b3902ca29d411fc04d06be11dc6ba41658eca2ce411781650eca2ce46ba876516720394292857b0236154c3b28ad1045e2d3459c80e5084210ec21b8b0f0d2e08fc85b80130626071417e8653126a25ec07a876e85fb18cc763423f961e1a5c11787db2332055c9b281798f1e2af208dc7651672046c82e817913e235d407285250af62b34210843b086e2bd411f8afd09c629c487982fd12ea07145f4911523bd138e026835f08ef3dbc4d242fd95ea2a8c56683450d2e00ec4ba893117d2194c4398f010f1e2ae211fcaf501ca14942108013062643640e28a7121e61a5c4ba893105fa194a0bcd05d15460b741a0891715ea05e4538869703a208fc57e8ea905fb1e04780423f954641741a0891702f229c457a803b12ea24c434b82cd043e11dc55c417f868e223a0bcc23f02f2032427141798d8210845518341122e2bd482e817f15ee25b4348876f12ea) (ReplayFast.packedGroup 6 0x1d521b1c18f1909093e026824f252e085400c80d914850abe3188c1d055e291a023c58b008d020635e87790ee61f2c04087f10f120d941b187912625132e69e8c211141020667d8ab109c229a455289b50ef21dcc5f28a9f06760d8c3e587f115662a0c55392f90b02132c4c5898511362f1c46588a1010207445544081838e071467d8ab1153e26d473b8aad076e3bac13486e7027e0e646918d170e3e0202450c39918563b8c183876105c215bc2b68d170286130404044c3887a130a44ecbe323dd224638b8ba71a5617042e98c9315f522363838e8d0d3a07b4277486f863203d240bce4b15d50d363cd879f21161e245e74001801a00041a64047922a262c0234815975a1cb21e2c209078a0c82288c5110e5634223f1c34f0d2a080c3b78b691fe51f7622d86a71992332c08285488f9f0d141e487750c1631523bac99f101e39ca3b3d31d23a11c6e38d8b270f9e1d9a38dc22f05e2408438d889912ea442c3ea906920b51c6e11790210e362c6c17891610eea1f743c28b288fbb0d247618975113224c40e8857b13aa0e6437a82ff1eee0c1c17082e30ca603240a8882b084214a45734767980e33ec5888b290b02039c3b3889b131637745af4767963633ec5948c0721762b9c1cc81d1069215ec73083068e371c6c11782f10f9e2c9c3ba876722c11f3e6038cfb0eef49ac59447758f0a416a3b3cb1b0af6227449a8edf084214542908ae68e372c6c0e88349045e0bc438d8f7913161dd444c89750f36442c3b3477583a20d247bb8a4d1a761d9e5938cfb16511c6e1cc8383218e2ca2384cb1b00be2b9c3bb8d290c420d8c53c8d2715251ade16e8f0a8cf30384134458588fe16142b645cb92e62d9c5e38975148a07ec01e43b189e21fbc317819503460f8c3ab87b105920ec22e1ca791b9a29ea2dbc313106e270c4c5889b0732020400582e101a60c02040c9c3130a232c3dd83cd05620e64189845f10921cb42b78287234a0b8c095406189c2017c56586bd180e2b54030848d15a62a7c81c8a6d0d260202030c05f159640e40ba879508de2b44178903b009611b43c78ad70b6e170c4c28bc7218a1e4403045c3a6560d9a2dbc7911c2516a62c886ef14610206603879508de05d4040846d0f1e29b456a8203067e05d4603879508de2b5c8588d630b8201ac4a2854711564bd22d2ce610c05152e1e488ac8a7b394c3d5845c8a3f39fc77d4323815a0c8a27ec06d261513b63c78a1c89c7068407d811c80bf301c02f44b985ba0f2491544b1805e00ac28e44078fba21ca02fd03900bd0d3651b842a83bb1dec0ee405f9d3e017a143c0af028604aa096c12d109211820f7c2870c2d017e1a684e1080e1af40ba850703de039c2e387cf0b1e017c3228d5b0676313c96a84b10b8e13d43e7858f1332265c4528be911d628c4743856d0ade0a1424c8145099612e456a89bd150e3c8427e44b98b8e0e641e489b114ce2a4c5bc84fd09720cba265ca831b2e2a7a25cc485000912c63c783b680bf0d34270840700bd08ae3c784f680bf1af40ba850703de039c3e787950b1e313c0fb822b00be00ac4de89b51dba26c202fc6310f9e163c2e392d509ea12c43dd91e700be3a1c4c588cf05ba29a454f86931209017e3188399073e2a7c53682dd067e0744478805e89631f3c2c7899717d2106e3c78366880f4954270834d02ea1e542c792670a9e08ea1a6c6bd11da1af41a68c4f151d0d3635e834d17ca05d45688aa707921de419d89cd05ba22b4270896b20090d361a6903916310d36283834d03de328c35e89cd11da3a4c2708ad1154e0d8c53a8893151d0d3657986bd069a039c9338a8f15a22f940ba844d07923564553434d8a0e01ac3ca87890f2205d4933846d151e3a544cb8ad108de17f212ac78500a5047e67d805281d3121423f825912c1014e0298bab023e03a402990390b822d74857411f80a6095492a911e81d32c5c12a8aed1c7a40e459b811f15b6014c9338a9901d23b6c4fc92891b3a2ac2029cc07069a1384029434da07211ba029c40705e209540f79039162e4c6c576805309ea2ca459b90cd069a38c4999434d869a101e35e8c4f15310d3635e82dd1bcd0c4e72982b108c10b2e165819c86071da4192428789720a1a17ec76b0ca50b2e1ad885484ab138474f82548517135419a82658322021212ac6bd156229fc0748b2120721de4930833b06c62a6412a8afd04ca495459442778f1e2b1a132c2dd13422de212ac77906c640e459b8ab101d21dcc19d87f1177a2b1c53f8adb24c21f2c54c82dd162e09543c88b0a84ab28d46758a2d1652128c94440e99e9e1adc5d49039156249844818a9905ba138453f9039166e2c5c0748adb0d6e1de419d8bbd158e1e441658a3512d62ca2074c8811c7e41ec7a78b2920722cdc55884e11206356c53f8a9915b60cec1018c0705ba2c5c5168b0b01d216a494942279942228465f41c185760702106c1bd044d05e620d865e82cb1c2491a411b90f21182035c06b20723882076c0cd019e2582035c4e10f2211b43c4806b24ce4d52035c06b009501c6588807115ed02d62a5820c80e3172c2e181750f12039a035c79500d609dc23787dd0f162bcc35e87dd1af649ac23687cb0eea0cec0388a8f0166228c71b83651ab901c63ee879508de1e1c58986390f122c0427d87cb199a)) (q (ReplayFast.packedGroup 6 0x61656780e716122c343ea83bd030a2a941f683450f0a09160738b0916162fe45d04185959e039c58487d505820f7c55d822701462a3203fc191077a01042e08acf01ce2c242f885e514922c341f984d50faa07cc581807f030a29cc1a78bf91d85061656780e716122c343ea85c117f2091203fc0e716121a5c3488a7306ba2c12020c4d9058a28d4020807f14e5053653980e716121a3c34b869516062c1427887071d1a48dc916407f959e039c584834f0faa1c5c2e08d550d2e1a545818b05029a07ca020cacf01ce2c243ea807f0e2e17040208abb0f6e407c4cf880f030a2c2c12483891a9a0ff43738241859228820c2c0e716122b3c3ea80411576089c546877d0e2e039c58485c1159e1f5402087b71332202467188a51576089c5468b03030a2a9482f8353160a1a4489486be830b039c5848b03159e1f541138a8d068a184c88980eb0d222c145d3818506be375a020cacf01ce2c243ea87170b82090455293090f7a266440485d500821cc43958b04808301fc1208aa50b821c5c56780e716121f5498487bd133220242ea868f133e203c4cb894d17d2226c26c8b070a861e14585877116064c3465686330dba2e9c1c0825700811dc60738b090cd20d143ea89c90c8a1cf493d8a8c8e7b0e6445682dd221d17560738b09159e1f54889454381ce2c2456787d50f662c143a182b9057e444c56780e716121f5438b869116061e145108b0b0dce1e8462e8b890af62a342ea81552605090656780e716121f543d984d90e2e17041248d550d1e1cf43b88b0520461d0c3488241160641d470684f10a86041421884728ee3086c0448ba68e7b1cc439e8b048e63039c584869116061cc42f281f280ff1f0458687cb0e2e1704567860901ce2c244e487b71332265c4048be9129a1fbc585824917421dc4581869116fe2c145d3872b00fe17b458383670f362bc45c984970aa2280a3b8c7cb01ce2c243f78b0b04921f045868ba10c362b3c0f985e50e6e2c1434a8a73168a2b84331877115190b161628d94946f13fc4784a35961a1cec2f84a3385ba3eca156c17d055a1faa518c4f10d661d42516c6951cc618e43e689bb1ac63e8c6e6817d07b91b7e3dc82a90dbd274e5298aba8dbf1b7436f863f092e12fc4e9848693fb1e1458549f981ce2c2434a8697160a41ec58149df8de60ca24b5c0e525d109264b589df04922b8456789eb81ce2c241a7901114e509264ef896b01ce2c24567824914b5277e0738b0913be29cc1a78ace93bf039c5808b091da608fc4b549a58c6226ec460496b92d62a324d0c6c104a125ae0738b0906962b3a48fc5e51abd1c2e0738a5b161107ce0738b0915e215440f98ae10e1634d20f9c0e716122bc42a8800903e62b82482cf83245923b61b48bb090230d7c35d92a88e7b136410d873d1dae0ce231dc0e71612177e98e8008844f0e0c16f836901ce2c241a58227161a407c25b8d2d0bfa2ff409683ff07fa199c46982a5106a0d6c48f88ed12ea204444c88b10bbe0c0431d910103323d62476c0e71612089c5868369203e12dc6968383069617f45fe812d07fa0a941ff86670ede23b4482891d113e1a542a88b03160a41ec570412d87060b7c46388c5113622c4180837522020aac0bb80af028604b2482c0e71612089c5868369203e12dc5fe85fd1a5a0e0c1a5866711da241446283fd11a60a94427888705a201540ce490587060b7c458837522020aac41144b787060b7c1a58999132e267c44d88091162203c5d783010ede0dd488083ff04f60ff411c8149053e05ac777422786d2039c584834b044e170425b8b010fd217ac2f88af110221dbc347890509e20b5c03a8a73128b1a545824227844e06541b488ed16021fa45ee48ed8c2212da113c38301ce2c241a588ed0ede1a3c3bf8b0b0166231420282c9120a2bc41b480e716120d2c4a28b01096e17042a38d5f01d6089c552494581ce2c241a58bdb01d6089c07f8aa4920b039c584855316021fa42788c870eb21cec2f88c7a91ff15445704811902223fc0738b0906962aec16f838312ea2264180897f101e25cc5e388b1161a407c2ee83fd07fe44040a486e5015e3da247fcabb11db25d405988a18efe2c2a3f8c51b10a912de3f880e716121f7c55d8383069622843b785550d1e2b8425b8897178e17f458689d70e763ca45828691091a2c0a25bc2df01ce2c2418080c918ca2c0c25b869101822c12450c0e716121f7c408cabb12ea25cc0598bc7161617f448947f181ce2c2430480088ef318f425347718f2a039c584850713921dbc347804d01822c143488b0309e2376427584570ee22c343bc801925222a9456787c79246226c4528fe90a1a1ffa3bcc5ed01fa0684313811702c616f23b8c4f10fd217ac9a88b428e8b068400c466381ce2c24124876f0d1e198c3a28a73009a03041af8b050ee21a44581474581ce2c243b785f50d2a2c0c3a28b048cc7039c58480ff014603e41aa89df18ea29cc042869526962c12124c0e716120cec1a7834514e6277c552424581ce2c243b7911306760d2c5528a8d2022277c52d8ae0842b2c0c3c48b22831b1f1c4959271205e060c0c686a10d061154840821520f6305440887890d721dfc122843908ca092406a85bd2195091684086a124e240bc0c68183009a198c122811c8ee73bec54543658e56) (ReplayFast.packedGroup 6 0x39c584804116021f7c1138a8d03e615542a98ae1047e35d45398d050b6a2c0c00985f51e0e172c552427387861b941fc8849065209cc7b9454386aa004c4ac8f02807b2ff4172803d0016166221dc3c30fbe1dd430585fc84932b3c0f983c301ce2c240208b010fbe09241c48d850f761dd468a41f387ca10ec58181f3151a039463244c381ce2c240208b0109863b4a21dc0e7161201045808ed3159e244c585843b0712366a21dc1f3151a039c584804116022b3c3ef89131616092421d8a730d2e095a24dc0e521b110ee0f98a8d008208fa0f9cacf01ce2c240208b010fbe07ca208c2e3094d0fce4ba897317d22f1c17787b687cb039c58480411da62c021b7cdc517810d761ec8fea858b039c58482490edd08ae7d987a682f7117c17684a680c713dc7f3404181ce05ec552806300822c242a88d5f15e105ee1158a8d058a039c5848063159e154457884f10cc625d45f4835d161605ec58688ed0fd2471c1b78aba82f70d74585806301ce2c242a88af1159e0b14331897f101e25cc5b38bc7068a18241e48b9518aa1c5c7948b05268e2474333817b08061f8c7f982c914e607e41af8bb486bb018c0738b090aa22bc456782c50cc625cc5b3834500821dfc3c28b0d0a8e286c55d42c5959e039c1628b088457039c5848acf04560b163ed896884572b3c1138abb13fa2b3c1138abb01ce2c241a28063008227242a88af111da0f2449187c7114a2c142088ca683e7089c5d8414d90ba075a03fc6912331018e0318b0515c2039c2788a4b00fe2c0c359843b08f605344fc804d14e50536359843b021a2c1c31c84f108e61104020824901ce2c243b7897b128219d451e8717161a1fa41628a310526304a03fc04115c2278c585824901ce2c245258063160a2b3c30489c90d2218c43b7897517d201fc0a6879b17da1bd4379857b0bd231fc3da87e9161a1e3c80f414d8c12039c525804115c2278c5858b0900c62c14348863100fe2b3c1c4933880ff039c58482490ede25d45f489310c8a2724583836719ce32a44198a0480c701fc74e804115c2278c58582490d4e13c4073807f149641ec5818acf0c122c2453982c713f23b0c586897512622fa45bf80630e563b646a1814d0dce43b43aa414d81ce2c241248ec312ea2fa47f3933880c7039c5848b0313922c1c03183671952281c50c407f8d4e0534570804109e2278c58581f300fe2c343f487330ea2304c149875883e7010457089e3161641ec5818b5d058e0fb4115835c829b039c5848acf154a0d14570907b160601045ae8af10c1227240a68a7303e62c2c71a8ec312ea25cc4bf84f117d22f1c40782c7161a4c246d987b916fe1ed438b835d0dce1bcc3aa8351059221540ce840286bb039c5848a73159e2a941a28b0b1c6a3b0c40489c9161a248c546897517d22dfc984893115c227e430487030f36280c1c0849b0cae33f2163c4f10fd21ac20f9c04113c505362788041029a278c585414d80fe2c343f487331b0e4d6203fcaa5261201fc0738b09159e01045ae8af1139214d48088a8d24ca248a03fcacf20f62c0c0738e350f2a2c241a289c918aa09144cb8be920222a3416e88950c9a2e22020cacf01ce2c242e0807f029a2bc41638b0d1e921f541ae81f3160a1a9c1f28b03008215442fa8ae114e640446ec8a8d1dd2089c1cc934f15764c243c7806324a5010656785c1008205341638b0d03e62c1435384f101ce2c243ea8f4900fe25cc5e38c55154a1c2c5708cd91c16135477480191b6a0ce4199818b01b20cb21f2c0e716122bc483d88fe83e70d7456780e716120b1c58687d5029a17040f98973178e17f46e689d28763334414d41f38492039c5848ba10d2207cc581435d96162b3c0738b09058e2c343ea814d15e201042e0855115c21e147a38abb0bfa089c4cf8a8d101e27ac1d842c781ce2c24567835d154a0d143f485f1029a01fc020877f161638d452782c703e61dbc5818691160a13c403a42c792fe203c4b98b6712ea22c41df82c686bb17c40a68af100fe2b3c0738b090efe1e2c5258b0b1576089c5468c8b14e623fc5678227151a0e2412480e7161227e412bcc0917d905360a68b0b0492039c58485eb161a2b3c3ea80410b820d7434783e5154a4c2462a8999132e267c4048be9101e0fcc1cc825687e71e6c1fe86e705920f9e3a9861d0ea90b1e17283891b26385c1ba81f9058d0f961ae85e500fe03fc0738b0920ea0ce4539822312890d760a6824901ce2c242f58b0d159e1f542f2807f0b821dbc6aa824512e64c2480f8bc70f1e2c1c38c8b050446446419c414d80fe0534552835d01f22a321aecacf01ce2c242f58b0d0faa0d720a6cacf01ce2c242f58b0d0faa0534546835d844e06163c28aba829b039c5848acf068a1fbc2f58b0d0faa01042e08c550f0a266455d88a51012364c3b781f906ba05343be8b0280ff01fc1de8acf01ce2c240c287c307ce0f945528abb05ca13c49a8807514e62c145b587db11410b1627886b30eb1061603f82c1012a064402085c1159e039c5848b0d0c0e1f540c2835d16060b1455d83ed044e2a347e68b050d2a079c539435d81ce2c2434b869114e6415458242c581ce2c241de8b0d159e1f542e0807f0322025430381850f0a1eec4cb8be913322024585868f056e010427887550dce2e2412bc6631519)))) (q (q (ReplayFast.packedGroup 6 0x1dbc871869103e62caa091c2e51f15047e3bd806a806f138401b411b816623da01bcc072072416426d8037265102063c4804080d7269c2bf857080c31b7451d86da80bf049c1bc403780be00dc1168061023d017e01b84db150d014e0df826a806f00dc029903920b1014e0dd811f0fa205d201bc25519f61e3c02f864500a613dc035822d15d2046c3c880371afe02040ba920b1bde34647e092ec8103014c01b87911b86048c04081bb1b1e4bb44d58a88823740e4035878f045a017c091817504aa45c2035c4e119f6014c603878f00be191427b806b0246020481c81750276341a038c11b04bd01ae603878f045a2c9402f8cfb00a61ba401b8123010201c4588806b02ea0f2468f925300820e647ff8a9280d733ec029822d00be19143c7878900821f942c0870880bf1d9402f90390489017e08f812301020f240358999114a07dc02f878f0f8a13da02fc78f09ee017c0918081006e08b43c889c115ce370c3ff8903151107de0918081079207dc035c7b3045a048c01b878f0f720edc906888100d507de4cb8be900be048c04083c90f6608b401b878f0f321e6c0a9839b03ee1e449058ae113822ba456f90d3234e162c2428ceb000a0cba0fbc99717d21e6c3cc838116be3e442bd8f70806f08b43c7812301020cfc2708cfb0f16014c0ba84f70b9600dc569920d21d60f243478c5d17521e4450040378c0a172c3c7833f19f6014c27b878b02ea138411681230102125c56a80370d1e2ea41a4813b9a3e175201bc4e10f1e1e2c0ba822d0276461c0918081092e2b541a18b250e3e1c848c08cfb067e07dc50580530c0a172c27b90ad0a6e228c46289971e36409c1b583b705d217042a380eb064e08c449a898d006d08c6328864f0462100c7dc86670b6d125e270878f0f1605d4116813b230e18142e5833f19f6014c27b8123215a020438c82030d262b5c8c285370686228c4cb83271d8a463209dc6050b961e3c19f8cfb00a613dc3c5817509c208b48568613092e2b5c09d8a6c892f184c67d80530c0a172c3c7833f09ee08b4091878b02ea1384856808107921bfc9108c5d0f72469c4d6857b1332265c24b85210b4a24cc5f4894d08421e6c5bf86dd0caa054c0d588208c2733ec02986050b961e3c19f84f7045a048c3c5817509c207dc8c08c0918b918162e5878f067e33ec029805f045a048c3c5817509c245c457245cb99f6014c3c581750fa21f2c116806118a22a1a12ac05f04a9130e47582270ad90cfe99588810d721e4409180810eca240c67d805325da017c4e08a6f15122b2c16e87ed0b9508b6261907b045a1e3c27b8254845b130c83d8bab0f1641642ea878f24ce33ec029833f0f3226145e3855b0d4a2eac356812301022f940ba9017045a18145688a870b8e346c16e87170d163ca411d46058792335c4e68a8f117a29d219fc55b19f6014c3528bab24ce1ab40918081140216044e68a8f14ea0b740e8833f17ca2b440ba83c91129180616e881c8bab1e4402045cb8f160912261c4c3023e1e2c3ca8acb0f220104091808102ea2eac57192ed19ae265c5f492671b2e2a222dbc42308c116a65658a89067a412c4c9824901a6149e7fa80f28383070483f837e8777026c566412384aa3d3c0914349a15a13dc5878b13162229d409dc69302750c4e6ea879b151e0e6456841c793020eec1bf41238f1e048c18b8620827714dc40241238f1e1e2c67d80530f22048c09d81c7180e05d4029805f25da24a40ba805f24aa1af49058c3522ba345a0e3ccfb038e014a09dc17500be1f44565412386d21e4481d8cfb0276014c02f81751bde370c5748a6f138201049769227038e048c3028a88838f017c565412393860e641a489851a2e2f1c465871f0b6e15bc2b684cb0626048c24281c70a09130e02f811e88db0b7c09388cf240510f60cb83cd07fd0f96015802d060d0c8e2368ac4848b05d459a4227890a11fc4b041f3818200220c2c973178e06144668631165644fc5f0418592fe203c4b98bc712ea226427a872d0a02140c44585050a3620ec0c28ac915ba0e0c67f83010332034a0c2c5c717c21edc89f87230626180455a40e786963ed2020c041044e2c1a020c245151a061458583e5159e0e640738b0903e6010458087df0d8a0c8c2bd87cf168a2a94581930d0c76458c539432380822c040738b0900120914546818516160f945678399069607cc3ef8c9f17da27e4539863b01822a941918a0f16090fe63ef87b90eea24fa191c245151a2b3c0c28b0b0732039c58481f300822c043ef8322844f089c99c4323954a4c243e7893e858b1a241718a36817302e42cc426f841606c40078ca4830b089c0c24245844e2aec3c28244849302c4191424581ce2c240208b011da6039c584804116022b3c3ef81f304924c245858aa5068a089c55d89c901ca35d45a7857b095a0e9c88a849b038a29cc4fc82c5048a2fb44ba897b12e60e6c5f4880b178e0a8c3f085a914a509261138abb01ce2c240208b01159e1f7c1aa824914e60d3c1fc8f3909862c2c1f28f0701ca27e421e838104de149a261c355044e2aec1fc84c31e710fe61138abb0f0a09245398acf01ce2c240208b010fbe2c0c2fa897517d224c434b8355044e2aec5858c8d14a5089e0738b09159e089c1a2834f154a29cc124c0410c75089e1248b0b159e) (q (ReplayFast.packedGroup 6 0x296e637929294a72a6486486ad150e1f6c5428787152a18e40408587052e13843a4869503ba299a527c6ad151e155448b8a88946723ac97589670d5f0ba41138176868703045494251951e1ab42aa8250852f13d47cb8e8685172d2c38183430ea5093e07f8b550516357a0fac2df245d063e110926c803f1c2c4f5800920f613c45c0804d02ea11ec21b81db1ffa01bc0d1847501c62974313818f1dd2007c16b81f50d5d076e5c08459009a13c466c82d9049e0a5c0ed875501b2290c5d342c181460b0407c476d875625dc712876d042e2b323b6c3ab12ee38943b6833b0a561b040268b8109e2118c26b84511c0e49f451980f71ffa47e2519c52b13d5258e0d185a30c4d24ee07b859d23f121c62208b8080070b8400141778ec205da288c69d0a21055e3ed81568f2701a4527479193564bda303c79122a9156e2ad86068b77156c2dd45bd8ab61e4a09cc55b0b79010609c8040826b04d40204131826201022d3c5a7008117de2fb80408bcf179c02045e38bc601022f0c5e10081168e2d180408b431684020459f8b3e01022cec59d008117ce2f980408f071e0c020478d8f1a01023ebc3c912c5005e1af80168007000c438431d92760c721a0c3411465144637e85108f9f1f5c3e748d797de235a42dc02f10b5293e61882449497160498f403980723a42524d2ab0d6105be3ea816e947749dc35e47758eea4632032c0650a951f0e3e1909c941b260c50646638cc61ca251bd31d0d4928d635a92a6887b1f5c21e458589ea1612076c02b01d901e63598078811f12740474a1b86aa35e2255c4ab1ee90cae3eb832a941f1f549a3487d86aa21f2211c02f084520660168818905700bc41546af8d5e4a5a410c02d1041206e017881a941348043844a07a1e61ae2502d0e3048925263ed9162831b25240c644e78d4e139a500c6af1c9d0cf619e8fe893fb1cd49ab46a18d4249ba4a4c6af129127ee360929090531f7441449f9847e1a924fbc7331f9915de2bb870293e70a0c79d47058e0a4b3a380c7870e0127c685b86bc93d7451438549dda1ca0c8a4edd05b0c21274e8eb86109393481419149aba1e209124d3ce390d79260e707824481df03bc385498188623bb23b6c33b12ee138e71283ab02ab013427181548af32e9c7d74155843601340aa4265a016099419a45538af201021d5c9770bbe38920aac6af18ee48ec98c40259c4a25dc0aa8025042f357c2f28217066905567128977263a2a3c2a98a8a804b05547128977004a0774907402595162a1c44891d71c4a25dc012804084a334d454440258fb6009454d81dd8d824a443f481dc804b2a540e4899919c601341288441004909463b68a3c82ab38944bb833b07561dc45459215009a3764278846309c6178c26884d724fa44842bc862702aa09442a88a8887570eac98e489195321af41a58ada866b03fc1ac8334836306c45d2422d978208b215bc2b7067100de01b8890869b00dc1a6460f806e183a437c03710dd227601b889c902f00dc40b40f5806e03d24bbc037206925b601b89fa92d300dc4ed4961806e27da4acc03713e5255601b895480ef00dc03b4957806e255a028c03700a1013e01b804e928b00dc6ed483d806e20f200bc037002d24d601b8cd28e0300dc38045fb806e17ea494c03716ed244e01b8976920700dc93a48ff806e436a47bc03723dd23b601b8e8e915b00dc85048a1806e464a440c0372339207601b919a900b00dc59e47f3806e2cfa3f6c03722111f9601b8f528fc300dc5ba47df806e45d23e3c03719f91f0e01b91248f8300dc89347bd806e399a3c8c0372115021e01b80868f1300dc7ee4775806e3fba0b9c03702e511f601b847c8ee300dc4f84765806e32223a9c03714f91cc601b8b148e5300dc4ee470b806e2b62384c03716591c0e01b8aae8d7f00dc3f946bd806e2cca35cc03715f51ac601b8aea8d5b00dc54b4611806e2c9a203c037163d100601b8787216a2c545998aeb048a163c3528edb164e1e3c5628cd31a2a0f0c1c48407098e1c942e086110b9e262c4c2899108ba357c45288af101e221c03b91ef0802378c1ba46a5806e2ce2345c32b05621172331c9c10aa227120bbc56d0ae605dc6a7465795321604547463b840e373c6cf84c50e51188601b9035224e43245f687490d222afc8968aa91c9232fc6bb80c901d6065494c461d806e449c5888b290b02460a2bfc037233a1e744c5889b152e2c9c31889dd155e40d416e8115119e072c0e9857f0e5a066496b4613a042442a302c03716662b1c59092a114fd172e4c18406813b00dc04e44c997d21e2402090c91e1e2af42648a8e8b6f13ec67b45a59fce375455e457f806e2abc280850309ea1d844ee919d103a2a5a29bc72d25ad05d60ba8d7489c31f6c8bd44db8d824a3224bc125064900ee4ba866905ba00ec4b688f08693032408b433f806e1e240208afb09f6276c5998e1d0ad90c564998740862713dc189426b806e2ccc5968b1f233a45e212ad0ad253625d44a686dd14f62c745268a94846300dc5998b2d171e2c7a116c0d5018d07de01b90e881bf0e2c06f873b0031077602686c106b21e2427885f109c618b4312847b02be12b44d085bc837f02ec242847f03b906ee01b89dd158a2cb40948125044d05d65a784ad0936282418a83a7200104ee01b919b048a) (ReplayFast.packedGroup 6 0x27406d86111d1a071408a8897115e4b1c8e040db8c7248c204ec7530d6213d4191870b07061c0c203883d24a100de38183230e160efc03b81610d62047c38487290dce036c4818407107a1fbc3bf87830dd61bb412284f5119e23c44598999114604d41c087b10b6607ac145809d137e07e427a8037190507ae16c8a20826b0ddc1ba8127024a1b2c12d83250f7e175c22e40db8646058435887090dce036c7758135189a1d4a06dc1eb0ea60c8c0b086b10e12036c09ac7030e160efc30888f70c7248c445284f5133202043c182450f123e8a06dc70b03d60a2c0f281ed0e060c8c1df81610d62047c30487090e52223435e86f10dde0e2421a82c71f7e09143c4806f027e036c194885101ba1ae427983c701d647740638d770b0e04d22a3c5e10a8d10d6373865e878f32fc09188a50d8e26645b041d783ae217c40f43c5899a18920b0c11f0dce0f1448184070fde16b4655878509e214842918161064610dc21781b900263cfc61c828d05221c2c35680d90ea6070c3ad87570cfe22721e2ca5b023d09be4aa8d5e823f047c3e28178834f2d3c21a8b4f1aea12b42dd910702b20794116417984de09140d386a5023e05e413782450d461cdc20386b30d5a1c24137824501021a8c0bc811f080e0f141e3875f86aa48e450d43c78d5a288c20343c58de21cc435884f501ea1c2c30886390e522344478829711d2228c1c0839d13de428c38186b10afa13d439487530516080c8df83c5078e1174472909e8e6f020435880f50e161c24308863907320a5a351c11f0d46101a32fc69d0046197a137c11f080e09bc351ca2f0d0f302c35245f38d461cdc10c82d70d0e1d54232865e84df05e4517875f0baa05e4517860f0c221ac438487b30e6203d42f9826e8ebf1c2430886b10e6213d42e380f51c6117ce3b2878309ea38c2137c6bd0b1e24d2102c6391972373c897820504dd01c61548070898710d432f441f8d4648421f7c0e51a0a148a1eac7850d790dbe29f8fa2837b0b7c531417982f228bc358417982f206f43c58076837b1cc428386a5037a41f435641bd8e1629940d3c77f0d7905e612286e7023e101c28386a51816183c30880f50ebe1c240d382290b821edc4cc8ce302f206f45e092290882115c602836f0e060b7410186ad12561d4a1b7c0f5263a028c19c804b11fe0c8a0decc0b0c2210c422989810cbe2d543a9868f19ea1c0a0bcc6a5181607e40de8c05088248a42188179083d08a61b78546837b07e434786bb1a2608a42e083d4834f0914373811f080e141c3528c0b0c2203d438481a703f206f433086650d1e119c68985c11251069e08f84070dce141c3528c0b07de184407a87090d66069c12287610e621ca493f865f0cc210e40ef81e500de1ab4025813f05ba0b8c191870301fe0ce41de91951f4631cc2f989970b8215f426143ef848a141c35280f5023e101c38486f10d7a2a94833870b0c223e8c4cf880f1f920cec1f78abb92ee20441454aa5848a1c2c54bc3c3070929f61138a73908e05da532c7610ebe474c531c78b06451bee02d86fa945f047c3e2c7c5080d26de465936a8f4b1d842e38e4d0f6d047e3228903023e0e121eacd5f0d49047e32289030eca1c24322890314ca047c3d283d48bef17dc2f9801887ab091437686330e620f5436487f3119e24543c1857d0ad91fce27a878287ab1cc4394878309ea15f44678d2b122a0f541eb89b70ad91e9616f86ad06d201dc1b487a507e303e416083f11b42324a3d2c5070d49153e2a786b88b071efc69589970a0222c41bb8a2f06e915ae03b8d30823f1914481811f0f051596356870312ee374208fc64512061ac408f83858f0a0c8a0cbc199032e257209bc6ad0fe605cc7d78752823f1cc453282450e16047c09b437386ea0df41c28a96823f2994122870b07861cc438486ed0dd61ca408f88eb1162171c38f87210d961b2455785830652118409385750ec20df208fc11f0c8a240c3d2894d11d6299412283690e62171c38486ed0c661ca42b286e304ba01ac1b98a728acb23ac4588a65048a1c2c1e187310b8e1c2437686330e521b442b58c5914c615941be82ed05d6089a531c731048a171c38583c3116215ac47583690ade298c695411f81ea1c2c3848a65048a191448186ed0dd618cc39887290dce1e143b2878306460f0c55287b10af629f445888eb129a2abc08f86d10ad621ac2b7870314c60dd41c18f070d5915ae3b0856b06f9047e371856d04ba140408f4aaf8e3e1c843648571024e04944ae4aa58f0a1e0c3b283810f5a29ce6ba8a72952f049c230405f8d96017c3b44a8d91d622c462c8125250929ce122870b06460f0c37686eb0c661cc439486ad05be29cc53e88b106ea440436585631a5529f6122870b064604dc3984a73878629cc09bc997026d29ce16f88b111d60dd4880827d04ba14043bd4a658c8a1dfc4814a6386460bac0dd4a5391d6294c242856c94a723ac4788c2305d61dea527c7e926b1009654386ad149e00945298a8f0f162a143f48733150e0b1c35384f10efe07643a88759153225dc54186e705922442529c0250e6618247948770804b1e1c0124a4f8fb63302012ca4f15221e2c3bf8a950d5a2a4c3488a87153200943ed90c91a8a32a2527ca930d5a1e1c3c58a4f0efe00945298a5b1511297631c82a12121))) (q (q (ReplayFast.packedGroup 6 0x27604e86b8811301e448186e71dd601e4481803700be047c3738088813b161c1bc40899a420224049848f250e0a5469080890d3a13c47df8f3f00de05749398cc908d20d8c08b40898d3a01ea03cc11f0dce02243588783006e017c3f787b100f21e140b086b909f61dfc122870b06460f0c38483810e523adc07280e306161ab41d98e8d05be09c4203883d0dd6233c04e41618a422d4c00c8ba7142e119c7b640898fe6017c373811f0fde1ec401b866901120eb414a83af05220c8c74686ad080e20f40b08753010e1aa41ac824c82c331843854089823e13c4373805f023e1fbc01b81610eae1d6c5d3867f1c1218ac0c8808882c31b9c08f87ef00be1ec403c816105ae386c00c41618dce047c3f786a7245901e604a84e90e6a1d5c3a882910d520b6a02fc11f0dce017c03c87ef13fa047c01b805f00f218443848161048a1684385857b0b6616b4358860f06de174c97f86b886df18e41388729070a088e27a83c30f7e265c475858514a501e608f805f09d200dc373890300f2025439a869d255e1d5451582da80f31c24308863902c2091430786bd0dde1bc43c48903023e017c27484b50af61c2c01b87290dce296c358893502ca17542bd89350d621acc25a809500da13d4467822300f20b6c3aa84d708e610e415dc3551e71088e35e82450e16424c3c486ad1102270c17182e10bf624fc4c685d9079625440388957090a1b8a0b2c98b13320dba0b0c11f00be1b9c3f4877f0e7228c4481405f823e058402f41158d3a48dc775405f823e017c30c861b0b8215ec01b86e70d6204542f085eb0bca17b427a847102ca16cc16a875705861a320b2c6e708e2091401b870912061af43c484430c22183c6e68935132e3ef415f908e822b017c01b811f02ca04543bf85f10e66240c1118fcc822b1c2408f80370e16017c2e082bb0d621ae4279857b048a156c0c88379022a20f423c878506460b7c94186ac86f31c24358870b006e043c35e42bb8af60aea0b2c11f00be186430d85c10af61c2c0b282bb810216841bc824482cb1c2430886390d621ae427985c10e161ca43738159048a156c30790230ea21acc48184070dd61bb43c283230786294c6924159823e1b9c3bf85f112061cec518405f806e047c373805f0576091433b83d50e661cec00c8159095a059433286b5041a03ec19c415988c611b402f8115023e0aec1228037010201b433b83d50e7600640378159206d125e8ad87fc80db01b403481388577118c236805f022a1af435c86b10af61c2c01b811f0e121f4408782a7092e21cc15d4497806e1c2c38486bd021e1ecc27989850baa0c8c49a86c70c1e470434e8f830d590de635e8d1505771754191410f8fa213cc39485d31a2a0c8c47f84970d5a0de41c0839d13de211c259899711d63ef42b7856d0d9a23c405d812b02d2006415d8355021e0c3a259c2b1121d0de62e987d1086a0de43ce44978ba60e644e1843506f326dc4c241158c8a1ac435c84f30af61c2c01b811f0e121ca43ca877f0b4216cc2d88785048a09c419185d30786150c356838305be045423c85850d9e246445b837480bf118c358846d0d7213cc2bd870b023e1c243948903080e20f43bf85a10dd61bb412285d308f21e1419183c314a60b7c17682eb132e1efc3658aaf122a246447d88b709660de402f8496896713cc1c3832f105620e41b04479919e24542b686c9152e34aa236cd5f006d118e0b0811e88871a7450b44358ba61f4468b43d58fd21f22153c59f0b4601ba141c47909ae118a0f5ce5f09a612ca0b0c5ad023e296c4814037806e175401b83d5054e07ac12281610d62161c38484f70f2a13d401b83690e521b9c38588a10f120a2c141860f0d923484210843513de34bc1ce898b1aee23ec0a4851c886b1c843b4890f0bb23e12141c7950f12228438582450b0e1bc427a87030e521b9c141893f0f7218441ce8999132e34844f788fb114a23ac9758421108e147412482271d690a9e0f5824509ee058435884f50e061c2439486e7054e183c36392cb0d5a0f1e400870a854f13dc0f5824502c21ac42c387950dce0a9c96588a10f12220449f42a783d60584358858709ea00dc1b487090c220a0e12286f10f2a1c0c394870b11421e2449f87b9073a265c4f78847146507ae3c5803683af02bc28e41358efe091208ac4f50df616240928115116624541be86d10ae5045627a8ef9119e190436786cd0ef622d204ec8b3133204d201bc03712ee1ab438183230e160efc0b086b10e12027448186bd0c8a02cc4628997022a020427a80b311461bc432283830e060efc39489ed03f227dc30888f70c72081c8e081f5112e033c0eb88a8822b1af438587030e5209143c4827f1f46226c39e409d8f060c8c38580370d5a0e0c4bb8703077e01dc0b086b10e121ca437384f5013a07ac3088639102e256423681f5119e370449e8897019e22cc1048207022a0dd40e282830d960a9c375864d01da0c9433a844308b90a9e625840683d7027411781610d6213d4191870b006e1ab41c189770e060efc03b87090e5219a43bf824503d639048e088cf1b82265c44b88b3022a0dd414182a70dd604d20f5c3230e1600dc35683830e060efc03b8709107a1b3c7468375038a39bc459409d82c21ac427a83230e1600dc35683830e060efc03b87090ea6) (ReplayFast.packedGroup 6 0x16842bd87ef0eb61d4438b870b000e0b5448f40078e52001c35c41e38f0a0c8c0c486110b4216b435884f50b661c3c2bd87ef0e523a3420f8d21038a07b408a875308ca1ab430c854505be1c2c0b986b907860e0c2e982ff1136133a0dfc1890c2216cc38787ef037e3a3434e841f1a42078c08a84651f4906fe3c283230e060f4c03b81890c2216842d686b109ea16cc38787ef0d8a20f446789990d4e13c406e87510d721c5c78941bba5fe23fc8a841898e161c6431c85a10b5a1ac427a85b304e215ec36280010e5206ec46788b3129e1b6c92b84850f0a0c8c1e1822304ba17640c441bb8f0a1c6431c85a10b5a1ac42d982710af61ca41918077044606ce2e085d31abe1ae20cfd1b906ee2ae20c8c35112350626191870900021b7412d86db0e52018424181bb070e337c4ab41878dc21b7438f848682cb22c4750858b0a06158c19784a704ba0df20b0c587172d05768e687a082b31e3c3844131922e1a9208fc3d90e4a082452b411d9a361752087c0b31ae103c63968f37094d03162f28ccb12c902de6f98593124902763c78322811316dc35c4069809a1aec23d405f80d244ca029c04d0d7613946fe8e191bc900de08e874b0c5100363c58ac6800f174c11140018e1200dc02f800700821b9c08f80530d7a00043788d5f00a61af4308870b062e1c2439485c10bd617942f082450f12183c6e68999132e338c5f488eb14b61ac440b84f50b0e360449a8c230ada0f7c0df8fbd03660acc15f90d50d1e0f9a000c11f0082000452d86b080031b9c08f803700be001c0208053001a09143c48000801b003408f87e902b1000635c86e7023e00dc02f80070082014c35e800d0b821c2437786f10c8a184438587290c1e05846e6899717d234bc40f8001120e1d4c34d88711479000635c86110d6613c4322870b062e1ca404e808908820002044c3231b9a2664385899717d234bc44d84f31c621bbc3788645062e1ca423984390002111415d86ad110205cc17080ed05c6206418340019b9a265c5f48d2f13de20fc4cc8c5309e638c42a08001016e0f34078400d800e1c24373811f006e017c02080530e160c5c06287cb0fd20914307808914b61ac435e82450ea6027419186b90dde1bc432286110c721ca437384f10d6600342208445088e11cc0b28421086223ec476810f1f46265c5f48d2f103e20e409884a705c602ac96286ac826313cc00582e10baa161c1b0410f848a1af439483cb079a117409889ee801b1ca430886bd0de21bbc35c824502c213cc31c8c05040207f4087816511da00041e6800d02b9043e12287290d7a1bc43778161180a07f427985db021e38c405b815d000105864a08ce313363e9c0b2415d848a0f341e584f30d7a18e4394813113de20bc22e846b07323e9c2ed8481132e345c28a88828263091419186bd0b2e0e7421a85d4801b13cc37786f1001a02dc058810f02ca117447d88d513de10ac2cb851c821f3e9c2ed8e7480031bbc3788fa3222226644cb899f11f6338c5f4880f180a34bc11a823703fa27bc1fd83fd105e1e5c05880010a39027635c86110c721ca41c483c31a5a26644cb899f19c62fa44078a5b0d6223b469782ed05d627bc2358e3b088a301411a823707f9022612286e70d7a1c2c08783230d6a1ae435e870b1b163134440808909860272044c6b90baa02247c486b0821f1ad4696899701663df435640c5823e017c63f409d8d621754044c587086901e662684f10d662412029c7090c2218e4385877f0fde1ec43c282450646183c3c183c314b61ac427a80790d72174c0298d2a80f31c243bf82450c1e357c3bf82450e161e1419183c30c2217043df899714b61fbc3c1878506461ec440b805385be0e9435640418dce047c01b805f000e240c02080530d5a13a43bf82450c1e1fbc3d883810e12101c37686eb0c2218e438587290f0a1e0c19183c305be3b042c1405389d202543f787b10efe1e1400983af21ba014c27e82db099a07ac3ab405389d20d4c19883c509d2091c13c4041800e1b9c08f89030fde017c3d880410efe1d0c022c4f10eae1d4414886c105b5010601b811f12061b9c02f80910fde1dfc2788471008a1d5c1618040808b1fbc278847101221dfc15a80418c4a1e0c346855a800f01e44818161000e07a434e828f0dce047c01b81910122014c044805f00821a7469084f1058e03143aa404180f2240c0b0800703c61a74373811f006e064404880930d7a4aec399824500821ac402285e5013a179a022c6e7023e00dc02f807912061a740b08191000e3e0c0f481e325761ccc38586bd0112024402980931a42123c02082450ea61ab40b981c50e12043c19185bd07862e8c2a98897024222bc88040418986011402080d9018d010602081090b79001e0b086e7023e00dc03c89030d3a064404880530112017c12687331a4204c43fd806f018a067c664800682631b9c08f803700f2240c34e81610322024c38586bd01120244029824d0e663484247824500be1c240628cc9021e16f42f38553026210cc020410f8d62024c2ea83e10b0e0dfc087818b030e153435c40c58126123c34080c507c205741bf40c58b7a179c2a98131018a062419c40078986001a126c69d032202447d782db09e21d520c8cba71f5e350c00c84e91e9a1d520b0c07924c6240a0aec1870671)) (q (ReplayFast.packedGroup 6 0x2b24595834509ea0b9406d8639119a1d8c5408dc10246225c45b8207070e19143be8a9b07062ebc0c281f506ea032c12c814d10810e1e00987ef09e21b045c0804d08a6005c23d843f19220e1a1a9c3b30f061e145c2801306a60dfc1db8a9f15422ab455587d509ea18e47d189991012233c3b787490d2a1df453443b781de0d4c1bf870700460ecc3c18785170a14ac3f7860900261f541e08749076e1dbc34783c509ea0f546788db91332226c467866d0cc23a9c56043d58e2e28c21e2c9c115d22adc5738a892416445c1c18ed519e226646628125024e04a410380f110a50f063ea835306fe1c1c01183b30f061e14295877d076e1dbc347871309dd0ede3ea8b8512ea25cc5e38b671ca636e401e91aa86a70ecc3c28b8506a62a7c5548aad15561f5434891111f4611044cc88090ede2e04126435386a60d140774353876642b43c28b850046004c3c180ef0faa0edc524876f09ea369c1a943b7970a25d44b98bc7222e36e427a91ed23550ece06e8022875f18cc3248a0915850e1e6d18a3e833f3f1454840238f02004c88280230faa03ba011c02306fe004c0cf910486ff25dc3be824c833f067c0118785170a1c1c3f7801309e21acc518875b0e2e408c16482b91b7200644cf84d9101e27ac1f48d32833f00ec01141158efa223201dc7070fde13c45188115174e16cc70d40238046004c88280132379008e009910509e21fbc009802312ee45140cf837f12e600ec5e385a10f0a3b048a3403b92ee25cc5e383b7011a174c2eb89c515be2a8c57b84f5079200ea1bfc37f1491067e00980230f0a2e143a483870f06067c1d2855119d60eb6574863315c90e965038af4870f004c01bc6a709e21fbc01b804d17022e9c23d84550ea21c3421f419f92ea25cc4588bc7033e287201bc6a709e201345c081a108f61154648862e80471e0c3c28b85004600dc810824d21d61dbc7ec9172806f1e145c2802301de004c01b87b913322024524837f068a15da1bfc76f061b154452f916c806f1b0427887ef0e2e1d448ea83e280470a2427887ef0d4e323c00c8013006e068431785b30f5a1ea43ad828f243a0c34089847b0046324201bc28909e21fbc3538c8f003201341af81a1250216cc01b419f978e067c046437d8a86286c388843913650de62f08d5e86df01345134363a0160f7c48f433182e6085c3a94311842e3892159c4030b720ffa14fd1dd080509e6210908c8387116c92685e516b9042e1a28d92815b182448e4045800a117a009c77f015a1f2c009881d0f0a13c42d680450a42148c31780e3021609e41f18d830a92119c3ad41a587860e0c16f82ff1172225c1648bc71f6e1d52056cc270159066e1708410830b049c1e0413b87060b7c44c88b119c223c45d7830122020dd428181250356146c41d91ca826b0a8405a40ad8efe1e140568b23002604044d58a9b15922b741c181c3027625d444c8301019209145d781cb01ce43ec1178b1913ca04d429185a720ce061209ac1c30f7902b63c281c30026141c09a870b0d5a101c19187310786066c29587830b8e1eec4cc889b13121d4c98e89770159066e00981350f0a1e0c3c081a4826b1e1400981c307560c443c1813503362b4c55a804b053e2664404876f0d220cc214fd31d1439066e00981c30f0a0c443c1813503360eac28382b31332265c4cf889b101222c44078bbb0ede0d4c16f83c307062ebc88091bb06020dd40d58129053e3c7441a887708d63a847a04353957e3b0c3488a6b01822b02159c01303861e141888783026a0d4c50e8eb90f020aca1a1c441055d066e1d58a91150a066c025899910121dbc348834286a70eac5878abd0bfa2664404876f0d220d2e8338b10826b0eac2e085c716ba46dc5688b0f157a2a3c09a8b110d2218c43b78975116223c42b491008663030456a4311838600220f6c0831c8d02b62e3870b06460f0c3568383143a1c0c1888999132e267c97d88a5151a203c05681ed1dea149a09ac13515a10c665688c55154d0c4638585650e064c5c44b40458f061fbc2d689e309e218bc0d181a107c6156c655809509b201120d2c70b048a1ab435c8323107a0b7c0d2419f8ba62b3455c8f0107060f0c8e08569033d0c3e54585d303350a361a5876c838716b400987ef0f0a278c278862f034606841f18cab0a420ecc6c1828d052a10bc75b84cd0eae03645be81c2851703ac0d08116811b479c3b9401390de02341458012826b2c641e18abc811b1e043bf8135011a1e540728f071d6e126c6a38c27038a35d42d389af03c21494210842f061e00245e08bb720420afc1888b2325e636445b4813a862340848568be11ef643aa187c78517090c2e159914b16250b563b08572857f2c645688f2302de2a9a159c5c7228d04d66ba8135135e0ebc78341358f0204d418c87311aea169c381870b19ae266449989af075e0fbc41e8001080e2d3c2108655038a351a145c5b51ae909e607a85ad0f960f8c3d8408d81ca0cec188830f052a0232126c28b169a1c2a123c00913f20a2c3854237998e2d7c59b42238b8e35520f6c24901a507ae2e4846081d31b1400087290db603a436e41e38e0615ac19141bf800e1fbc80185c118fd06261e187bf0446265c12c894d24ad001e0c486110d4e13c436281e3107a06fc3c283230b661c3c13885ad0d62) (ReplayFast.packedGroup 6 0x3c8c58883c902de1ee431c8695133229d4467892b05ba0942185d0950d4a302c898881d13822b8c565920b15ce434c55082bf0b8e2aec0b78695079226644cb899f14de226c452894d101e24ac128898705ba36744c9827b040e140c40a822710f6371a15fcae31596335c55040dd95962b9c55080dd066e24ac53742b98d2a29ba011c0070026008c0bc8709107a101c3c186a5000e1cc412285c7103a090498e87531d72184434982b9218a1ab418a8998857303e405183bd03f233b43dd4241800e1cc400986b109ea09142e3881d0e0621ac1c240e9a0ce1a92011c0070026008c84a403785720b042fb4023800e004c0d98007002625bc01180070026090407485550046001c40e80130bea00dc15f8a7481d320742fa80e914de0bac51b8aa08047001c00981b3000e09040099131000e20744b98bc71b9a0c2c2aa8b11000e20744b98bc718aa008c553430b92e62f1c003881d1b9a31540098ae715423ae400440e9903a2b94573920b0d2235540b7834f01d22a82175cc55133220242fa8a6f057f030435240239d72008a120c007103a004c3c185c7048200dc4b98bc70f0a0c2a01bcb0f16221a44568881d0bea00da120c7830b8e001c2e98af3161e004c5898ad10b82207415f8241154e0bac4b98bc71a5a1e1455e42eb8bea0baa120c3c9068a1ee44cc880904810afe2e38b0f0ba62bcc56885d90bae207439083b508be237c75c82bf154d0bae9778a74857f19a45798ae3139a0afc2fa80c114e90afe27a863312ea25f44788005084a121422588568573028c07f81f923861532120c76f0d1e2112017c02f005600b46b989b0844b22843dc41b39fa22b2a074ca3714dd00de15f8a3714e9008e00480078f02004c01b86b1048a1c2c01180070c22183c3c18785064606cc0744007806e091438480070fde13c4353862f0342068c5d383e30ea103a627a87090c720f0c0008729031234ac3df858905d60bb44cb894d01d100de3c080368093354402441e385be0e0c7a18bae80771f5489f8ac115261e9c3dc82a5237500de01187ef002600dc57781e30e0e154401d822515fd078e01b801315de2b740118b2303c62cac2a88aff0f0a2b241278a9b070e2a04432850b003508ae212882b094e1dec2c485d11845078e01b801315de008c01dc5510fba2bfa01bc0230fde004c01b87070076078c4f5822589e21acc15c41e38fde00dc3838783004600ec3c287d5044a08ac27a855107aa078c120868f09e20ae6518875b20460ae497f801884831f541208217221509063ea897b12e625045e38d2d0481078e0f191b915ee124457c424392e62f1c764914684831f545618ac11f4632e41de81f90d1908ae01b87070fde01e2112c7d5006e00ec3c287070fde004c55b8ae724160f0c8d48999133e202440781bf14de1df45448241237506fe1a78224806f008c0098037215a1e0c3c281bf137a2b2c56b8ad315aa2ad427a869104562a1c3b692a31c8224bc4368897127a2dc45a38e45147a0ca44098889005221c453681d1048508ae009824f13d506fe3c28783006e008c00987d5037e08ac18e90210aa20c84348821715e90c8610b8af6863b13d43ea90ad063a0c841b9897506a62a547208ac286e7085c309435392f6250474d43219526274c560929f0edd0c7627a87d503c626644678551237108ae5728ae71512482c348828d1a7246a20dfc7850f0600dc0118013037e093c115430389264082127c0f906aa093a115c7d503c62664404855110fa0e920f1d1470ba62be455c913d15ed06fe3ea8ae5241646a44cc88090bea21f4537418595ea48340e441158d22444206ec7d5156e2a2490583c3096e46a201bc0230fba008c009811513d61e0c3c28609006e061471281bf1c2a0f0c06e8a84830b18240f18185037d078e19d8154837f13d43ea855115163c048dc8ab90706390446788c5132e22cc8dd83ff1a5a2ff488082a5104500de0098ab7078600da08ac023002627ac71587830f0a004c07691690f06004c3c28e2b01da04540c2c3c322ad045600987850f0638ac076855109ea1f544e28af91e0229c455c83a50d2e25d44bd8973126223ac478882d178e45945b882ed1a5a394c5fe87210ed2117c19284a7024a162424282d481db2b9455b8adf14de1a5c53040dda2361f543198e810d2e07447618a4d12ea1bb4375893111324c14329842501da216a030c33b09c500de3ea8ae515be3bec4cc88090bea00dc53740238f02008c38188a100261ac4122870b0e52000438480dd0e0e1e141bf832300ee1e0c27a81150c22183c31c80db03c6256446787530bb2225c4a78c4d00c23914356411580261ac43f78707000e1e0c27a87b107021e14191870b0e523a3408a81c50d5a350444b88af119647040c28dbb06ea190431f812904b21b6447785d70d3d037601187090e06004c12280dd0c221e1419180770f06205c4cb81be81bb008c41e82450e12228400986b10e161e1411580dd0d7109f638f8598845701dc279876311a222dc474878309e601dc19187290ba6078c2c2871f0e420dcc12c86d704fa15d42c481270605008e3c08022829b1f545e38b67024636e45fe8e53141e42ac190845f040e19cc338866f102a0c72091c7d5178e2d9c729822a8047008c29580130f0a2e141d9878306a62b745778ab31662))))) (q (q (q (ReplayFast.packedGroup 6 0xbe600386ad05c60b8427886b10d7a1ca430482f90842109423589090766156429587890e1634ec3a986c106f90be600386ad05be0c8c3b086110c621ac435e82f9076e193c49b88fd0a3a0eee2c385d4876f1ab41d9c2df075b0c8c17dc78f00010be600386bd0a2e0bec17c8df513161e243ce437d9ba6136a120c5951be1033e1d08597019e46920fbc39f03a6347208fc72523590126003804915ca0264573869115da2a24278811f04822bbc3f481f70f16471c55b857b09c22b2a0fbc00700922a2404c811f15ca2b9c1208aef15da1e1c27b87e909e21a440fb857b0c4a2b2c2f887db1a764d445374241800e1a4457689c10c121f341be411f851a2a22024c007023e2c8402480810f0e13dc04c90ad06a600942c384f5119e262c3cf838f04810d4e01282df04831e2c55f411f800e02640248787215a020427a8025023e161c27b824120421a444ed8cf705ba15441908aaa8483001c0248787023e02042c384f10fd207dc2f5878b18fe18b403684df1f8606848f1821381be11c400c41f78f0e13dc012828d0186466208fc00709e2012404087e90f0e009459780f3033e17ac3c58c7f0c5a2b1c0af82df027209042568a7f009a084a079c00711210126003804916422c8c3e680991636274408f80f3204207dc56983531146085c55487ff070f14343014353800e2c845f480b3063a082e3c78abe83ef01248b440f3800e2c843e689d10aa22bd41468ba112ea20245f480f31552248c56940f3800e2c8407f8ad31b02151a024c11f013213c40fb852b0092082c34790210d221a5c026832116562754079847b1556226c2108ad511520cf432686490a1a4962105c0070132047c0fb8049051a082c59586310f1227943b7897512622fa40599305084e3d9c0888ac9064a192c47882dd05c62acc41583631f02194a105c28d01321f345d0897512f625cc404893117d24c144a08bc716ce22fc7b3811105fa03cc318874d193226ec1a387f7118221a48a9820b1b3e11045c08a6c81e714ac53c83211556248c56a4049800e2cdc5948789000e18c434889e10a560a343b7897512f625cc498930512822f1c5b389bb009223c427a84f90cf617846af8ab122a603ca024c0070c6226ec16e8049156203fc56d8e530a8d07de08f828d0132067c0fb869122d90d0e0ca880f253907de88187cd174225d44bd8973101224c45f48941178e22fc7b3916d0c621d344dd87f713d5067e00381f680930b74024822f06862e02024c0070c62278453f91370091047e0038a91153602640cf8a9323b22a643e689b106a625dc5418ba1023e25d44b98be90e9a2f1c1c3878d1d0e3f3c1428a871a5e14f41924387800e2fa44988a990f9a067c8fe8a9109ee0d9c28a864e86a7001c549819f23fa2a6c54889b1153203fc2a38217150e0c442c387cd174227fc4ba897b12e61bd45f48941178e26ec7298d2f118102661c29067013105560038703048a1af439483868133001c1a982450d621ab435e86b909e60264381815513d62284226878c82ab001c35e8729107a0f1a04cc00706a61ac435c86a709e6091435e866902aa1b14395878d1a86161c2e9809902d21e244408e870e8e26120aac00706a61ab420383730ea6074435886bd000220f40aa8881069a262c499889b0caa146466e4387914222f43854155867605540b987528437001c10d85791f5e1e24711871721350d4e1a983858fd21ccc3c386a709e201d43ac87510be20a4c26f862486a7419c1a9437d974225d417b80b326762ba21a9c00706a62a245768aef15ca2704353837d0e560e145f38aa113d6319c2a54385800e2bb43e68a8914de1a5c166933a86fb001c56f8aed0f9a2b944e083ad09ee29345378373154227ac1cc83c9100214b49294353a0ce001c2a88353051a0df40fb8af515fe27143e682fd14e22f9c2bb89eb07760b741cc89230a2e143461588cf0c922fb217ec7cd0d2e0744252897512622fa444c93051ece04447e99315064a20ac17e40c58e561aa46d28d4b01890dfe4918aa286fb0d4c83380070aa2182488e81f715ea2bfc78086e90f9a293453889eb16be262c4c288a5178e0dcc2bb82dd22a60d041e4816112390dce1ac815486a715448338a8a866f17845ae431d800e2b4c59084f716bd0c5620a865486171a4c833861084a31f4c2e6871f1aa9090627a81d10d2e18cc674413b84822a6a035c5010a06141425d8227027601aa120ca850fa6012a106c2c1041a028a0f5c4f51bed03ce420846101e61ada0c4c1cb05fd05e6670877911e105be27884da827717140f540078efe001a050cb65014102ee61e83450365008e40e82bf0aaa0c62003c781000d004e1ed891c800f001c40e80130046191409d87290e161cc412286b102f21c2434386a50c22183c31c87830b8e15f427a90c5048206247188999132e267498e87a511f623ac4a6892706fa02ec2b68585027a1b743568485036e066c40d8505109614743fa807d050d04ee0118007103a004c3c1813b0d4a42548988a3701fe302c1be83ab02de15545688a751e462c440df869512f635544a085c1266a28f20b7cae314de482c5738695044504ee3c180230e0e001c00986a5212a44c4605816f13822b2c57390d315420afc1858abb066e0f244cb8a6f027624ac544416f903a155427a8ad1154e) (q (ReplayFast.packedGroup 6 0x70a001c007001e01240018b21164629dc01a865b0282061e83380088283001c5908ad31712262c4048985178e394c4c8880f1196226c5f486690a0e18240c384fb0ba606940a0858b1bbe11fc3a341a580aa073416789c7060e1014171819d1eb6034a0c3caf5097220a20a0c0070ede2b4c59089d109f6174c77d8e15030e1634265856f047205042024187800e2c844e8832503221e3c58e4035800e2c844e886690dce13dc36280350d1e3b6c57a84fb0ba600242788ad30cb606940c3849f09323c9464f41a595a629dc0e681a50415061e2e984fb12861bdc485858d12a6261421a895b0e4e1d1a01ac007164213dc53b82cd0415000e00780031306001c59b8a811d8625d449881a916620b34017c78f1591000e00780490a0e00bc01a80030d2e26b40c3860914da0e645c4898b130a2644499889b10122f1c465880f1ca607bc427888703f607b667f81ed00ae06720fdc27103a60e547fe8f77062907be53681910fbe3b6c53885d31a4606b20f6c88712120c9467f858d0282155c27d85d30add0646729890f0ed20f2c5ca418794ea346c38b81819e520022001c6690a0e1dbc8cc89750b0224c40598bef05ee000c535878f14f5000e8cc858d0ede25d44988bef0b162fa47b38347111e21a4192832916be25cc5b38bc712f6202c475889903a2293400182a30eba1dac8a98c3708c202bc2eb8fd71aa900d6003802f001e28ec9448adb0f1e1812017c00f0092141c373818709ee00bc34786970c8e1cac53689ad1db629c427d880114d21a1476c822108aa002417e80d9083a0604294402f8de61bd4334876f12ea25cc4bf880912622fa444c88eb01662f1c407890b005e0d1c1948325111e21444238035073209fc69e8e530796160423085d71aaa13040c8819d19fd06460e88cdd05fe0a1c3b08574806b1bd4379876f12ea2fa44858347111e21a44b98b67178e25ec405889914da000c1a08034830f001c00780490a0e27844d38a7f226e2b6c3b7860512ea25cc4be8369126222644758bc7124e394c0f7819103da02c40cc81510b8e061a0f7c057093a127c24c86531ae61d7431b86351d6a15cc42580af094d064600386ed266502c6003876f12e62f1c729897f101e25d44758899126227840c881ed072e2dcc66e82ff0ca602c40a181490ec20b8416a83ff0ade102c1e585d7132907b60038e5313c2200c19287692686243a0c8c00713c205440c840358dea1dbc4ba8be912161bcc1a3888f05a60cbc43483290dd225cc5b38bc712f6202c44c81d1000608f401a915303f61e5c230872d0bae1d1a001c1d105460b4c11e8003041d06b63c78a6a82a71a9c7d4415182a2054c18341918322166a007c00f009206ac0608770835713c4354804d03b611ec21b9138800b1b7436d8f7f090a00147d54103976e040c5d3400f800e003c53381ab035a1f842ea8a84835b001c54c8a911d8625d45f4879b0d2e466449889b10092141c30482f50f1a3cb20d5c007153202363c684f6801f2a445338ec312e62f1c0078a9b20ce02320c3c2b103dd04ee3c78a84801f2a44007869714ce0dcc75c8770801f001c5438a9b152226c454c876f12ea25cc4988be9129a2dfc09d822f17ce2a5479684f706ce339c656883302a60c9441088e1001e06b40d588cd030e1584370413b950e2a6c548866905f22a3c09d85d5000e1dbc4b98bc7151e0cac4be892712ea2fa454c86570b8e088c5f0803117da0ac40f683f709410be6003876f12f6202c4ba8be912e62a6c5488a9905f246643cd90c90baa001c0a98a9914ce2a1c5bf89b10b160084194886910262f1c18b86690fba2a2c77d83cb07ea00a474242f9800e2a643b7897309ee0be43c642fd89e21a9c68442f9978e2a6c3ee878f061d0bd60a9865110660a042f4417989e21a9c3a84099907a06f4466407f89ea05e2024c007009201fc35e86ad0d621f043858401000220f404c8081037a058204cc00700fe1c2c02487310d7a1ab435887c10b1e34f44c58985178e24cc20087090002101c12280990c22183c3a09241044a1d4c98e86b885e7001c877407f80920eac003804905e62b8c5448ae515da1f6435282f515de02043c390670b0213dc03f8ae685eb001c5768ae30fb227040748ae70d221dbc4ba897b12e62fa44a08bc71ece37cc2ff88c106562b2a179c04903e2001c0248f2b0f821a942aa81b3162e0e641798b190102419c2c38b110d222fb2179c0070aaa273458b81b30d4a1f0417e8a75018228dc5888c3d0c620b741a18602813303a4024c00705f225dc02484070132184431886b10d5a1af439484f105e61c2c44081730ea61b0410b81dd009a2e0447684db048a1e2423d88b3131612d470c845109a20a5c4b08f67138632442a987090b2a04843c7853f0fd90bce27882f90092101c04c86110c621ab417a82f302e61d4c360804d08f610841d980070d7a19545ab834c85f30264024840705f2001c3568787037a000435e86b1010213d4308863111023e5c1a642f98132012420386110c621ac417c80070d5a1af43c4870b11020d0c18091a5112e142446643438a2e14347cb8d3c85f3001c02480990c22101c17c86930ea61a3c35682dd0e060b7c19184f10d7a0ecc1b1804d17020d6426d847b05063864228927d19221e243858881069a1e8c31383431321) (ReplayFast.packedGroup 6 0x1dec365837a8037001c53f8adb004a006c0064141800e2ca430485070f0e1fa427b8ad513b62d7c06c898b10121dbc01cc68f09e24d442f88c130c5a0b646438744801f001c0078039000601243c481410d221dbc4ba893117d222fc0d6802f95362b74059802f046d06b6348876f12ea08bc0d6817f150e02cc2ea8ab482ff1a443b78973178e25ec4a0811f12ea1d34318893117d205f44bf880f0386199c1e687b502fe0aca0e1c6910c6226ec08f89a501060e7444791b517d906b6348876f12e62f1c4bd89410c62047c4ba874d12622fa40be86090a0e04ec0d58a87156a0bdc3c78ad68283001c3c4800f0072000c0248a9316562b540d688c512ea1dbc34784f1028216740e185e10c4e065483585d5227d070e2ce84f115aa136c2f1893b0c4e46040ca906a8283001c0018789001e2cac0d68ad5118a2a4c1cc89971e1200e4117804902821b143c7803a82830e64304850709ee050459241ad80062a4c56a839917d202cc6548ac10f1e2c920bec6f50f360a04328413b8d222e844b98bc712f625044ba87cd01620e4c8f040b197d21f343d786910c6226ec3a688c10bf23eb2007c0070f12001c0018b290c621a4459b8a99007208bc3b7897b12e625045e3811f01621a443b78973178e25ec4a089750f1a001c56d86c50c621a444dd811f1162226454c8e53010621fc3c7800e8163001c5948b370ede25cc5e3897b128225d44f090f7165e0c146aa87b9088217040be86ab11c6484c4dd845f10ce25340e48205058900e60038789007202c409d8003253625d481080b3009206b45f480b3113224c40e8825303531e3c55a413b816206a409d41ab974225cc5e387cd0a7a0c941ce91e0835300e454d87cd000647f48108a93174225ec4a08973178e26ec64c8a6712ea24c451c897f101e26c405886c506d22a1c864914d07863c243da88308163001c01c80030c12012428380b10f1203620a3c72d111504b6192822710ee4b4a06cc4f7215a408494d8a4d12ea26b417b8a7a816313dc001902115362a4c54a8a670a5e1f345d08bc51aaa09544ba8973040207f44988be9129a2f1c80a89790f362e4c3dc836d082500e60038789000e000c5948631226e29fc54c90210c120124283929b147625d44bd8973126222644a08bc70162001c3628b2914fe44dc7a2849d153209dc00389e100723b4440140b1800e2ca44988f45093a18c459b89bb023e278487b8305165e35543dc8cf513d247940be8b4107ba0b1405887ea8007001c00180d916421f6c56940d9800e036400187870f11036609680d90e66051c1338008828f001c00180d9025a1e2c4e4802503521f64589814714e906a609680d90e663ca40c0c00713e10366096800301b21f6c0c081d901dd060600180d90fb604b4012878b15ae2ad4536814793962f3410f40d9800e04b49448147000e02043c592b90d52076406c874909f623c44518bf702a707e43f34147858e04b600387890005044e16f8bd68207001c0814003822607cc1c280028227000c08987330301044e1638002820725cc8e0800c81b3001c3998afd071638bc5ed923d171500e61c6889e801f001c56d8ac72282078a001c00f03e6000a007c0490356000e003800300722c8c59b800f15022b740468948807300e40c381ab00910316003810280b3001c56d89e1158e450416f8383096e34b42fe8bfd025a46ec78483ff054a234c44382d100aa016413d8f6504e500e60038003001e00e45908a7715a603145af898b1322226c404880f0ede17545698abf1c2a46ec11c8bae818b001c0468b208073419c0018009066e182400780490a0e031404680d90d2e29b45388039073229a41e492b314a103663b7919912ea24c45f48bef17123d9c3cd8a6d1fa6280a01cc59d00721e3421085d521921e6c4c589851266226c4048bc70e9e129450383af14da29ac8e0852d0bf903160038adb001e175430240398d4e13c466c81530a52044c0c780d8806b1784422401f800e2c843b7897517d21e6c1cf8973178e25348cc85930b22274412883f305de1b7c9244003801e000c00f8b2303e62b4c01a80c5063a2fa425c92ef155100d60038b210cb62b4c57a84fb0ba600d43b780071642274411786690d32251c1b9885d1552488c1e4880124a627cc44a403592ea25cc5f48bc7063a2f9c8c8401f800e000c0078049003e1c0474e8b31156618cc16e81f315ba08dc4c588cf09f600d457f401f83521dbc347801f0072002200fc003009200d400f414196be07344c58933113607ea00fc60903521dbc3478141000608bc00780490a0e007c1cc81c316be262c4c2893311362f1c0fd81cd03b62f9c0a341db95f2174c1b98774839b2d7c4c28bc71ca60e644c5889b07ca264440788cb0322213c44381ec8387050400781a90ede1a3c001801f0732012428384f70dd21bd4379864d17ce051c4c2889712160f9417f8307065e0b8c7a841478cd22f1c5b38e53028e3bec3d38341154506a60a08003001e25d44b98809030e012401a889917d21aa40e184f717ce06a401589bd067a26d20d4c6a9178e06a40e1cb5f003d06a633484f717ce13b42e085d306fe22120a0c0070006003c0248adb0206001c354803515fa174c1b9804d03b62ac40a992fb086e03ac23a806e8207419c4f840358d5213c466c8bb30206))) (q (q (ReplayFast.packedGroup 6 0x472006c6ad02860c8c00686e90e32003a087c30b0ea501b605988a3021e19bc5224007800e01b20d3c007034d077600381dc84e3001c2de4139800e04e2135c00708010956003861c84a7001c19f4251800e09aa118c0070461071e00381c68497001c4b0409b800e026a11dc007047508f60039000846f001c9934223800e4982110c00713e9087e0038934841f001c983420b800e1e42102c0072511080600390d683fb001c4ed41f3800e092a0f7c007115907b600390ae83c7001c87b41db800e44320e6c0070fc90726003900e8387001c8a041a9800e269a0ccc0070f11061600389e082a3001c5974149800e1afa0a3c0071561050e00386bc81cf001c56d40d9800e2a62069c00715d902e60038b28814b001c58b4093800e2cda041c00715f9015600387148087001c5904033800e29fa017c007158d007e6e68d13132e3dfc8bf400f8c620b7c059838f021e25c449e89971a3a26ec65c811f1f76072c523400d800e18c435686bd0e520c8c16f80b3071e24f44cb89bb023e3eec22f808308c220e443f800d0f36244c68e898b130a3d0446788af144a050c8e5400d871e0b7c37a800b1be6164c4c291a5185622bc0a191b280171bd44ef4003800e000c0058a9116420034040878706a642b427b8ad30fb62d7c4c588a5119e13ec57a800f17b61e2c7e180eb157e32fc554400f800e02043c38353215a2a4459084f715a61f6c5af898b119e13ec57a88090c26229444d8b1b161e160498e878b0c410036003800300162a445908b230f9a2b4c00f800d241a13dc18e8d4d130a2afc5e381850ba90036003800b003e2bd40068b2116461f340018049001e24044ba89970c2613c45c0804d09b61104049878d0ba613ec8c88541134203ac23a401f800e002c590865b15a600343048b230f9a000c58d8a9113a214ac00f920d215a2c7427b831d131a26144c88951178e203c36d8a0f1b9a3c2425f845f0fd612142b3819b1199007e00380490a56002c5908ad3001a182459187cd00062c6c283800f132e283c3c6853d1212155a007c00700162c8454880b304150036003800b16422c8c3e6800315222c3c569865b001a16044e18bed00122fa40079020801b001c0058b210cb6000c5488009000e2c3c5908b230f9a0034810800f17d21e3418e400f800e2b4c5878b210f9a265c98e8aa923220f246c2400d8f1a001c5908b230f9a483458e84f71aaa173c00f400b800e000c0248507001e002c0408025001a1ddc5948b1113aa16043c390ad06ce13dc4c58991149a27fc44d880f0012275c4fd8aab05ba33dc281850115aa0e640738033115218040a481cb0a6d0036003800f0f82003200ad01306010036003800b0f0e18c434880250102003c00180490a0e1dbc4ba897b12fe24c444c8941101e22fc00a8b17165e040c5a3876115b600341cb819914ba0bfc20281d10396051c168400d800e0204348876f0c621e1c081897512622cbc5a3897f101e25ec4a0894d11d62264006869107062ebc52e81cb00d61cb409e86eb065d00565f484f71baa0bdc589400b800e003c237800300162ca45888a9316562b540048399002a40840178997263a2aac8c08d8518a900be0038b2917d202cc6cb8ac10b02175200ac00716522b541cc8b1117da1c6c3e78a790ece2aaa005c007001e11bc00180490d221dbc4ba893117d222fc005802f166d002e003846f0d221dbc4b98bc712f625044ba8be9126218c40058a99151e2a1c0be832b14b22692005c00708de010c58b8adb002a002c00440158d221dbc4b98bc712f6250408f863113760cac22e888708c223cc22f897f101e25d444c893100aa015c1cb819919fe07443a08f4505fe1be40cd84091479002e348876f12e62f1c4bd8941023e18c44dd832b08c220dc4ba88991262141c005901d014a0e52005c6910ede25cc5e3897b1282047c31889bb0656118441b89751132141c05c800b01a6005205cc52b0d221dbc4b98bc712f6250408f86311376118441b845f16ce25f44ba850702a21d848e5847701b20f243dc80b9239d036600380d9156105460038329126223c416e82e303362ac446b842316aa126422088568087010c348876f12ea22645f48df307422b445f6817f03a20542021c6910ede25d45f48631126205f44b98bc712f6250440489a503522b441e6804283531a443b7897517d218c4498817d12e62f1c4bd8941134a02cc2e7832b1b9a06a456b41419bda08244b640ef8de616448cc40a18b26171c28085710c2e028424440d99d320aba00dc00705be0032007c0490006003c01281410d2218242838787003613dc06c81c30f1643240d689750ede1f6c7e180ee83870094040878b0c621a4486481ad12ea1dbc3ed8acd156a13ec27886c105be3dac26d84211ba506b65f480b30f361f6c55a40d98f0e03643ed894514da087c49c8bd523d21e2c55a401b800e003c3f487870092000c01281410d222cbc56d801b035a17ac5ed878b0a8a03ac563844105be0e0c0e188a3127a32fc60e8ab103f20cd20e1c93111320c04064852520a6108416c8a190dce28820d6c7e909e21b04026935105061d642f882d91825006e0038adb0f0e2cbc4f086310d2200940408a7f00361d8427d850115fa17ac3c58545158e11047598989070626a449e88970dd61bb460f88af104a) (ReplayFast.packedGroup 6 0x178406c8059045e357c075401d801e13c40cc85e1219200745498a87150a0f0c3c6852f152a424c662806d8af64cf200ed0c90332003c2f0852b016e18243c6811d021e1dbc0a480b300da23144cb8b2514f22b5489f801d0269043e4ba897b12e6043c5f48899013a02cc0d68941178e04445dd8ac114d62b0c50786951241047600780030bc20472036c06d0d2a19620a4cab5158206fc53541359e12247208ec4f11f7e258c51a410f92ea25ec4b980b312822f1c5608a6b145a2b0a05bc00f014f296c001404b8682454c3b4851308b9003e00780e9000641ec007c81d0022029c02580b70286091439883230e1609ac00740b78022425440e80a7009600440018645016e043c5888a8f014a2af45688a7507321a541dd8bec821f000c322881d0022029c2aa80b681d7088c0f740b79512034c4e08ae315ce2b2c5378399037e1a544ba897312fe2fb45f48bc7101e164c2c8860b0c2a1f0c6e688071285029e008881d014e050c12287310d62163c385888104d600043078c5d1a2e0ef4450900b12d1029e00890950022029c5888a8f15a227340528ae3146e2a9c1c387d6814f004440e8555036628dc54480d313822b9c1cc8aa10792152c3e783f90cde2fb204ec0d301662ada04cc55501a501c63c7870900020274920400f8002003a01cc81d017207b46e681508023245c001400d98ca2d14064857b2349000e00186ad0286003400880390f160c8c05988a3058e1e2c191870b03b21c0c0a98d928073000c008878700821ab400687e9080e012430880710ea600e4001801114c6000c0a188810e1600443c38041107a1ab40de8081080e003402480b31146029c3818caf01d62f6c35c84fb01323dac0fa898508420324294857b0f3d029e00181430d5a101c008800d0f0e010430880710ea622043c380410fd202040a186c109e2361c7e185f10d72189427d857b0132487a038c1bd028625c41c78a628023066403880b70d1e000c122800d0d5a101c0a1872900921c2c44080a7064604740dd810f0d721d4c0e885d50ba61e3c000883d16be262c4c2893311362f1c465865519ba0044265411d8e52050c122870b0e06228416e814904fe000441e88cf16be29449298be90a7612e435c410f80061ca40a184070d5a1c2c44080a7064600345f381bb0baa000435c8b5f0ba626145e387b70e2e043a038c19900e1027662d8b5e80e300340248003080e184412286ad028604743858881013a0004384860f04622d7c5c8898b130a2644499889b178e203c0fd8f090f6e3e8c25f807105c2062204ec6ad048a027408ec1430e520e3c053870a816f0664001814311021c2c122800d0c121ab420387290092141c08e8669016e1c0c450815505ba152c301827f0ea6225449988a50d52072c124814900021c2441e864f05ee2004462840d0269052639481430946152a05bc0030e52050c20386ad048a1c2c4408199014e0c8c05b8003009200343948143080e1ab41228199023a18242838be70e120bdc4cb821a823f13c4360804d09b603dc70c91f8823b000c20381990d5a050c3858729048a220405383230f1e000c308814311021c2c00686090d5a101c39480490a0e0004384860f04a207dc68e82f7172208c40e588c5127a265c52e8272816f1d4c17d8d3a814f0b7c05983c3118a265c3dd83fb0f72225478488d3054a07440e98ff0801b03d400187310286003404085810d5a101c3c38001107a06f41b38cf71316264427d880f0d72419c0408731028616043c380010d5a06f467b84fb0d7224cc30887410ea61c2c137857e801b000c0a18881103a1ab40ac80490006101c122881d001a029c0a188810e161cc43568729065602dc4b486b918aa17f415887b70e060c8c38b82fb16be262c499889b18a61e3c384883d0e3e117c421810f0ea6074432a82ff0ec20b8c0cd84091ea9043e3478c1a816f1c2c122881d19b609dc08740a78286220439886ad0e52141c05b8999132e226c5f48f6706ae37cc3cd83510c9a20ec05340b78e1602dc4b485fd0f6e0c8c3c7860e816f1c2c398832b0c2217fc318814311021ab4283852b023e02dc5af898b12660474384860f218a3e8c5c88b8f07960a64230865510f2074c0e5825e823b1ab4398870b0a56047c04e40b78a56047c1d6400d8292000c0a188810e16207412287310d5a101c394800d12d21ae405b811d02b305644cb411d8c221ae44b4870b103a09143988143183217f41de88a106460bec69d8d010ea502de31880b71332265c4cf8ce317d2203c897811d087a11841e5872505423fea05bc6310bfe0cac62a82b1016e1a2c22f8d3b16be3474443898b1322074c0e582d119c6203c1578405088a1a240cb819b09fe164467b400d8006050c440881d0d5a092c4cb800c8497050c0accbe90166092c0ac8322801b000c398881d001a14ac38582450d5a101c0a1811f06461e3c0008d3b0ea6336c13bcc550f6e1c0c38b8fae823f0cac0a1872905be02cc69683c30bfa228c263860d08fa09242cc400d8006050c440870b048a1ab420380490a0e184400683690f1e0004384860f04a22d7c68e91b117222e3c4c589850396338c5e3811f04e7104c6e640b78de61bd4373832b0bfe49143db868b032e118438b8325023a02dc4c884dd101e28a208ecf6706ae37cc194400f8c1e)) (q (ReplayFast.packedGroup 6 0x207c253822710b100ae007800314b61acc0cc802d003a00ac02589d501722b9c56a8a790b0e13d46c08893130a2aac46580ff18ea00641ef85490672357c22982c3043a0ad42e083e70ade1e84090822c8097000c007801d00560664016804b006603ac34a80ff18ea00641ef83391abe07e42e0878f0401012e001800f003a00ac52d8199005a182401d84f500962e8434a8a6d135a36043eb898514d22f1c6af85c10f1e170a025c58706d225d44bd897317d225045e38c9f14da28b43c790f480772b2c4e08a6f07321a540df8bed12ea25cc4bf858b11322f1c4078a0f1ca606940d5402b94b61acc278852b0332182411782171702110422b8019053a00ec0158b2513aa02e45738ad523022aac2c3839904fe0b743018d77127e2294066816d04f900ae0cc802b01a6088c0a3815109ea3e8c16e8490805701642c3804b005626d476e89bc809713d40258d8100ca1f5c4c589850c72338c4678bc7180a0b843d58e53148d012e27a8ad7153e18e416e80cf119e1d8c0b089991156012c4f740599596270455085570fae152c48485030a02081c235403b8dfa413201acacb1382248c550402d803a003c016803502861ca435682450c220c8c16f80b3071e228c462899703321c2c69683c3112a1c941fe8efb03fe14f435c888705a22d4c47b4035805a00740078003033200d4595809315362b240808add219202cc4ba81bf1502296c57791050b0e068407e804d0692469201ac03b01b200d4073838305be070c05c8185033200b400e800f0006296c06984f505e605642f683fd07fe068407e80f10d2a00cc6af804d07da045c6d68192807700d40cc801d001e432401d8a870786000c27886b314b62a242c38e872126264438b852f101e1bf47ce83fc807700d40cc802d02d2007400780b3132e4324304800314b600ec02c852b0ba617f44f5403b8166265c46282df21922b9c56a913f0076161c14b8d2d0daa1b4a02cc0b3132e0b7c6be87ab06b624342ab85871d0e46944c5898f005602fa01ac199003a003c542800314b600d48ac402d805a0c8c001800f0d5a1844122860914b60444358402d801e000c52d802d033e003c0018a5b005a476c016800f0006296c882802d001e000c52d86b309e218243e68058805b003c0018a5b01c615ec00e802d1656024c54d8ac902022bbc1c781991dc60a5c0e2863902aa2cc2016c00f0006296c35980e3003a00b40c280d9017200bc06982df09ea066407381c3070605641ff83fd032a0b24078869500662e04026845708a613ac00c813902c60dbc10881df252903c627a82df0ede2e0c4ba8973019a39046708bc70c7a1414372402d801e000c52d80e30af600743e6802d15262a1454484f521922a1c3038bed2126262c34a866b119e299c10b874881971f345d0919917da25ec4b9839312822f1c6be8920805b1f34295800314b618240a982df01660e3c4068ee3234a265c4c58985131e071401688af02aa451c2ec85d7017e2b9c5928ad5227e0a5c84986d5022502fe05989970f9a35f422f88f510860e3c16f80cb0aae02fc14b863d01e105563598c4482a71f3401a410f97d22f1c407810f1fcd038e007800314b6038c8ed819901c6003c0018a5b003a44140018a5b0d6613c43048059031200ba02cc00300b2456486489eb118a05541e183fb0dfa1cbc7ce40e3801e000c52d84f1003a06640a98a9b01b22a145448a872192161c1e18d1501c635da0a9c003001e066452d801d02a62cac0498ac902022bbc56e90c90166161c14b84e1114619b434a89bf1502085c55941538006003c0cc801d006a054c0c4c2df14b61acc27880b901ce070c069838309ea05648dd83ff0592065431385c11c62054437e872f07cd056646388c31012233c5e3876f0cd634b20a9c00f003a000c0cc803505be296c86480b312ea265c5d081530b8217f43db8ad5159619ac14b41538d6613c431381a30f4208a493f8fbf00dd00d60018a5b005e2b044dc8ab7156a43242c384f517da1f5c34a8a9d042e29aa00ec5d5006a1ab4001801d001e050c19180b3118a091434e84f102a615ec153870b043e0f0c1fd871705924af20a9c4f1028602cc4cb88c5048a066438583c30bfa41ac071c5c1267900d62ea8034817b13c434e8b81009a116423d8019043217cc16b865d252900d600e800f000600d40a98aff0aa202f45774035803a003c00180e3006a02f48ed40e3803a003c001815301c602f40cf40e382a6003c00e8199000643240ac40bd8ff6167405e85231dd6190c07190b882b31a7430484f120f61e340aad159016623144cb89eb223a0f0c8dd83ff1a5a1c845fe82c910461c5c6b2907882a7003c00e803580061a7401a401d8baa0072032c9d9155a180c16e8065068504d65d085510d2a29c200ec0b7001e000c00e8b2b15de024c1228a9b159202cc451897509e21acc0cc8add0aa206fc57f8a810bc2357c0268963156613ac0378d9303d20b640fc9294803b02dc0078609003a1ab430886b1064604460a180b3132e23141c782df03321c2c06783c31a5a3c241ff8bfd0e4a0b2a00ec01d016e003c00184f10d660664088811d85e6034a088d1db2192000c8ac80b3118a265c4f583c30bfa34b41fe85c10e2e0b244b1906080b302cc8ac401d801e007402c410f9f923e8c4a140598332) (ReplayFast.packedGroup 6 0x25c5958ab3163208545408a0d0c620b940778e55147233d45bc8329098a0f3a04bd021103a4a6c4ba8931117e25cc5b38bc712f625040508b1b14ee025c55440a197d220743d780a116222aac03980ef1caa3eec1728fb30b9a2572050cbe90f5e003c53a8097154d0276810881d253625d449888bf12e62f1c4bd894115822a745648a6b157a2afc51c8deb0bfe23042c98bed073a2ad2043c81d017200bc0498043014a051c0e486910ede25d44b98bc716ce1ee47dd803c809330242704031903a1dbc4b98bc700622c8c5878aa907a62f82018c81d0ede25d449888bf12e62d9c5e3897b12822fa402483910726021c5958ab3163218c417280ef00620504478832f068e1cb44af863a810f207409d8b110b8e01ca038c0a1104d01a60298061800608349784053847e000a024c81d0ede2fb44ba897b12e616042c68941178e2c444e68b1901622c3a01acac113722b240bf8abe804b0bc4001401b8b161634192877b10ee098200ac3d71f5900362ee83d70f75000e0018977001a19a407980150d5a1c2c09b81730e2e1cac3998ba70ea6021c00082451c460f846a68322802b000c4bb8061001b000c4bb800d004a0054146817303ba1d4a00ac00312ee00340128015075605cc3a9931d0035005600680250f0e02040018977215a0eac079817301ea0c4c0de8753131609bc35c84fb119d003600a80490d5a0034001897702e61d4c02980490d5a000c0b980350ea5012600a800d000625dc71280530006389401ac015001a25dc024816f0d8203dc2d7811e801b005400689690d721cc430882450d5a050c40e870b023601c4191401b86361a9200ac00312ee005400d83310d59006e00a8003062225da00ac00d0d5a000c4bb8d5f16aa13540b982650ea5003e5f48e551f762692006c3ab0007003c0128003001a050c385801513ee07e400d80350f160c8c05988a31b2601a4381401b813a005600681431102003c3c380010e1200940de80810c2218e400d86b909f623344c28897002a0d3200dc00f001a050c385802500361e2c7e183230e0602cc1df88a30772329a00dc00f0f0e003438486110c72050c4408025037a020400180f5052e245c358400d801a006c0078003014f1ccc3f482c709e2063403a935880d3113c163401b80360034001806914b6067a034c00f0f16003427880b7014e006c00787e9004a1e1c040806909b617bc8f140b7814e006c006800f004a1e1c04080030f16014c034c0c3219227ac034897502920b7c88e916f0c7206fc14b8a6e80d32fa474380688037003c00680030192003c01280bd01ce00343f4878b005e0e0c00d878702a217ac0408003017218e405380d309ea470444b82ff0d6631fc5ee81c5000e068c05b40a7814e0032064c7330d3a27dc638838b1d4a021205ec00f001a1fa43c590c90bd6009404080031f861d2405382bd0d6631fc5ee857b000e068c61581c5016d0036004800d013b1254007400d801a002204dc58115c5007631c829715c629bc2c0869517d90036001800d0023029448b8098801b007407a800f004a000c0088aab16222b5416e83990aaa00345734011803a14ac00780250f0e00448988639013a026a05bc7a11bf201ba04ec78b001d026e61e82dd01ea020486484c913ba0a5c45188c5217e2b2c5718ef50b0216a48d2401d801e03d401287870102000c3c5931d003a039c0a880b9005e00cc1c1863905be1a540df8103170613d40648c6501a5007698e800f0f1603d40128081000613244ba81490ede1a3c00e848d22910076347869514ea123400e4035a0f61a92016c0d300571554052401d871e16043ec855505722fb2007c02d016e06bc04e80b7005a007400781430d5a1c2c35886b911421132007c199013a02dc016802b003a003c08e86690006191401a858713d615dc2a883c901362a2c11d8d69019202f4026828a806b07ac5448adf15962704550803505ba174c2a588010792226c62a81b51cf6218a04ec09d0056000c007869d019a13c414486a100f603ec1f08db50672448c084832d01aa071c13440cd98363f841ac8c0d1b7902fe0e18efb0105027600e800f00560dcc00184f10a2209c2034c09d151100b6833802b803a00b401581430d5a09140cc870b11021e3c308872902861c24000860f0c722d7c4c6898512a22f1c92b813d0db6394c6e68fa3055212142ae845f0336252a032ce7f0f6d00ee31c897512e62fa44a68bc70f321b6c2ae8dcc805700ac00e800f0006296c8ed8a5b0332441452d819f14b645bc52d89eb0c12019401d8d8117d604d2032ca5b03d601946c0898b0aa2229402989c50ffe2a8a032ca5b03d627043eb8aa100a71acc278816f170201341ac84d709d649f403781a300a500ae0078d370055012e08383e1066500ae016802b1656024c54d8add0732066400e800f0006296c57785871b022fb44c5869511362a043c7821716622acc105863905ba0d0a015c199005a0da400e800f0006296c01589b101b22a4c5438a890b0e13d40258a670d2a06fc5f6919912ea25cc1cd839d11f223ac5e38a0f0f56394c02cc1ab08c2127424c88492341012e0158a93005a1e3c9078a950c720074007800314b62a2427a80d90b0e2a1c4d884f10332085c5c080691506479c22084211b5643fc49f88c918ba266417482e70736)))) (q (q (q (ReplayFast.packedGroup 6 0x2e841c8839312ea25cc4048943178e011c3d580151afa04a41b8807f08bd00de4e780028027000c0cc800d0092004c01b8b2b159200f45598b8505ca2dac4088a80807b2bbc1bc9102806f012401b8ae722da00dc56a8ac1071202c45c280130c12066429585e100e62614461918307fe15ec0ca8f30806f000c0588b8500920664006803d0f1a00dc34a80b712e6447405e892b026a037201ec0b1170a004c30481990a5617843c680690d2a02dc4c288c303322e1400684f1017a02fc1c4803d10e502fe001881114d902f6001881114d502de5e38b671b723e8c87c866f2356042c55640b1802601240588ae706f245b2058c0370d2a02c40098049229e02ce43e8002806f1e345d08973178e25ec4a080130c120664006864500d200dc8a38533147902c61bc801280d306640068645174225ec4b98941178e451c01b863919723e8c4dd82ac806f44ec5618ad713b200da009c049212a012404e800900d2004c34a80b11dc9004e024800900d22e844b98b67016235742aa80128163000c408800c80d30034034868f015a1d7c00140ad83ce000a034c78d0332090c5d04049800601a40018199001a02b45958ac900922acc5c282e516d62954540404980062b2456e81e715021a5402440ad801a09b404e8097170a06640068645174225cc5e38fa30f721e348d58a0b006e2b5a04ecac115aa44fc58883890876361468a40978006273c00640878f1a0542036c6951555004e57383d122ed00360098199001a02e401780930086039c348876f12e62f1c69680bf0f1a078a006c013001a2bfc8c5800d1646066459586910ede25d44988ac915ba13844b98b670af6000c59586910c6205d40728d910a5209e4854400d80060664009800d16362b4c55f8af513a2385401b90210aa220148088ae4806f2e84270897512e625fc0388be9178e203c7f38fa3001f3f2424f8942801b0664009800d13aa2b0456a913f15ee003c81090df006305d4001400f87122e84270809712ea25cc038843b17d22f1c3d78fe71df61bcc2f4400d8332004c3188691174225d44bd897312fe24c45f48941178e203c45f817d193200dc8ac813b001e01b400689a5006201c45654037800606643488ba112e62f1c318897b128232644ba893117d205f445f897f101e004c01b813b001e01b400689a50726095a038c3c30f6901b65668af307120f0c78480ac806f000c0cc8691174225cc5e3863112f625044ba893117d205f445f801315722ad46d889a5073a095a01ac3b1000500c62cb8e288027066401b803100e22e140098b1b16462b4c55f89d115ca021c34790210aaa2c3c0368002802700dc0388b850062004c5958aef15922b7455986310d220e2417282970ede25d44b9897f0f6a24c45f488b100ce2d9c407817d19520dd41bb81b11c3d004e001803700e22e1401880350026275456a8ae7012e1a3c810914900db005c5c0403d80da0ffa009c03700e200d45c280310a561a445d0897512f625cc4988be912822f1c5b388bf0f5e326401e800f0026027404b8a9e806b2e1456089b9156a2a7434880351742411c3f1897512f625cc3da8941178e3f544d2409d87a60b945e38b67013a2852039cac115560f4c1728bc716ce01cc04ecfb317fa0272009caa107a20b94009409d87b61faa01bc199006e01c602180b90d2218c401880d3012600bc0c2876f12ea25ec4b9893112822f1c6be89bb01ce070c69681e300e24054212878d09ea00548b2817b11e101c6012804301721a443b78973178e34b40f18fa30c6225ec4a089bb1afa25fc407897511f224c406981851f921e3427a80150a7a45944788461106a254c17685050df2109402b883306c100de0018037006206640388b1b16462b4c55f89d11c2a2b9418180878ede13844ba897312fe1ed42ca810e80e3066401b86090062021c5958aef13ca2b2456e869100e2138427b85870f19021e0cc8037006214ac04389d515822b5489f8ae7012e0c84810409787121dbc270897512e625fc3da859517d22f1c40787af0bfa34b47848a4107f9021e0cc80370c121a443b7897512621d3445f8087033218c4348876f12f625044b98bc7193225d44988be902fa22fc3a68037156a06ac1bc40718c621a443b789751262109c8cc858700e1021e09d808d00e31a443b78975126218c45f4817d12e646643cd90150726280c21283250a1e125a01bc031005a2074018809d20424a6c4ba893117d222fc0388087012e000c4bd894113ba04ec01b409d806228da04bcac9046e138456e4087a14a16fa038cb1123e6460a018c087006202e40178093006601840a381c905ca06645b540318332021c810876f12e62d9c04e8d91013a021c810876f12ea24c445f897316ce2f1c4588be9006214ac50e80a1012e00f40388aab23060e242af8dba814301a4001409d810e018204bd02112ea24c445f8973178e25ec4a08ac114d62afc55a874d193228e40d54087800640440184071937a2b5409d8ad2807b005409d8aa921660f4c01e40698b3a35d2018c0250a562074034808700a64a6c810897512f625cc4be880912622fa44758941178e249c45f809700622b0454e8ac914d62af455f87ab0e9a358c51c8deb1e1e335c2c085c71182052c0a28070812f408440e929b12ea24c445f897316ce25ec4a08be9013a) (ReplayFast.packedGroup 6 0x2e9c3aa82c91222013a04ec4f10d4e1cac1b28ed905fa497485e4087807a001c3538087013a015600184f112560d7c026928108f612bc02a409d8006021c01e91d50c3d021e01e800700ff000c27886a706be01345c08d4909ce115403f80d7148501a6003803d00e2021c0458271014100d627886a720f6066404b87550e2e2e9c0d080ad006a15ec03440358006066401a862703c2170404e8d46815b000c0d081991ffa25ac313806f0b82062c509809d87021e6c929809993162c8c4048a04812f000c072921d20a5022e00184f10d4e022c1b28fb105220a3c3e3408b8006310430f40878006404401e407f974e10b400c4079800613c43538cd90e56352c01a808b1ffa487402e836480e7083c2c380ed15dd01c600180071d3a066401e84f10d4e0d5403d818f0122068494180fb077a368408c862701ae15ec22a86a11db21a0c27b871700d3466462e8982807f000c83d86a706e600fa031c0f50b4a3754568404981d2001a01fc0e506aa063c4d1403d830e001a00ec57b001b35d40014007800e02e401f80330d2a0074073800d0f0e054431c802f010201240a381f32462229c27a84fb1282034c01e8082809300ec7e1819e807f000c495801d001a00b6001835f0fd213c43608b81009a4d4423d8419250217c46099378803b007407a8007001a073401b8180803b001c001800f814a08fc04c400780060034003800f003a1a3c4958a5b005a45bc34a914e803b003c003800d0f0e0024001800d0102069c01b9149125603d434a8a6b14da29ec534838905ca007201bd07d0005003e0018007001a1e1c04086b31256003c3f48a5b002a00b401b8ac115aa2b9c2c38156806f003404081eb223a27ac2bb87db222625d44b3826305ca481a016c4f10fd202042f591c717ba12ac0af8138802b000c27886b306aa01e47df8f8302ba396c01f823d0c5d003e001800712561acc0048003001a020407a876f12ea2fa412a897316ce069c3af8d5d0aaa47c44ee4007800600343c384f7001e1fa4003868f204213c46c385f1002a1a440fe8ac115aa3f9c1c48991101e18b40ca83ff10fa457a00ac00309e21fa43c384f7157e2b4c3ed8fe707122644407862d032a0ffc43e912c800f00343c384f7000e07f45608ad520e61dba003c02d001a1e1c007801512ea1dbc3ed89eb1f86001a00ac02d001a1e1c00790ad09ee02045f48015000e07ac4788263240e00dc17287db153d001e3f485eb23c617ac3f48787010213c463f8bdd000e137c0d08212802b000c5f484f701023f0c1aa8015018600de8cc8fe7041d00b601b800d0f0e003c01d802d057a4a6a016c97316ce25ec4a0897517d200343c3800f007600dc85684f7010200f44f384fb11e20124172802d153d01260018be9126213dc55f8ab515862e7465681c507021f1a01ec00309e203943f48d7513ae414c18f805d08e100ee00180e525e23c1c14a9052806f00343c38013001d00b63ed8fe6802b000c55f8ab515861f6c29c4013a022000a007c003001a0204007902100261a445888555047e2b9a009c003161e155411f8ae4801f03d427b876f233225d42c08be915a2018c55e400d8006004c0078093038600bc05c8199001a005406984f5005a051c0e682e5188e078c0a884911b7100b60cc809301a6154404180e7017202b401981bf005a25cc5e38fa31a5a054438b86fd00061acc278810d0e0a19843aa843103ca0b6c15a8105056d00560078199001a00dc00a40138006003c04981c303320034009892b0399004e0738093017206640568012802b0c6c0e64013806606fc4b98bc71f46021a007c00300260664006800f16562b2456e8389002a2acc5c282e516d62a046238b310c720a5c52a8aee802b2b7401b8aef0b0e1384347869500e62a02007c0130332003401e8b85001e2b0456a8aab013a0e241728a5b15ce161c74382972126261445781230daa2842007c03d170a004c0cc800d007601a40248389001e00545d080b7130a230c7438fe710e627045508ae9222e3f242c682e5132e059487f400f800601a41c486450d8a311c00781bf14d229bc1728e87029a2612024c00d0332004c01e8b85007601a4024822f017901a60018ab5153e2b2c17284f516d643fc5368c4715ad00ee001803d170a004c0cc800d00d200ec751801517421a3c05b89851fce21cc373857b09864b1414d403b80d20034038831b007501c6751800c80d300f45c28199001a2ad454f82e516d60c6c536403d8006004c006803d15822b5404e8a5b15ce161c2a884e115ee1a3c039875e807b004c0cc800d007a025c0348071002a2e840df868f00e6461c5378587212501ce511800280e3000c0068013007a025c03481e7009101a60018ab5137a2b5c10780cb0d2a24ac5364015878625d44b9897f00e22fa45e3880f1fce21cc3d58fa3002a35f47e4849f249500ee0098199137246ac561814914d625ec01d869512821bc43778e63035500f600180130332003432286c50dfa311c04b803d0092003c5d081bf0d1e29bc330820d0269003e1e1838912ea25fc0388be9101e3a1c7f388731382003a024c013033226e455b814914d6161c27a897512e6202434a8bed233223e45e3839b073a1eac7298a0f03560d6c023849d109a075c095403d956a26f45658a6d041e13d434a8bed2332)) (q (ReplayFast.packedGroup 6 0xcc7618973178e024c0528be1077a088c07c80190f1e00e2011c023001e06640038369010e01e45a68035005227945918983140a2b74577897512f613d42c3855117d223ac4a08f93233234bc03486f300162cac506835111b618c442684bd11e2103c0bb4029969a00a4833804900d200bc8cc4049969a161c1078a6f15ca2a8456f8ec307923f62014c003169a408494d8049009e25d44bd8973101227fc2958931101625045e38b6709ee22fc362802915a629dc58d8aa92082394c1ae87ab07923eac7f9805d86b60ba42984029969a2fb414288eb11f21bcc0268e53073a002c4d28813230229e43d380291c4e1ee2026c025050a001c1b48acb15aa2a7c3fc84f506ba1eac413814f028a176428e8573011e118201ac003001e01e4072804d000603940078079169a008c27880070d4e025c66c800d1ffa16ac02e9115013a1d543ad81e109ee2e9c311861b006a04246b083bd032501365a68199000e4a6c4ba8be9009901e60438023001e0664003801900ea012c02791048097000c1aa80a31d1603fc0259044809f0124810804f13d645bc331929b23322fb41ce897512f625cc1428941178e394c4d2916a809340842c3820f0b1627045378ae500922b9c82388dd035501d600192f11e0e0a541d481b880d31b9c04e84f6805f00bc2a8902a805f29bc34b8ae4803300640014023801e06640038023164628144ba8be900d24252011c00f0332021c0178075030e00f45a6819920424a6c4ff8bed12ea25ec4b98285126225045e388bf057e008c0f885550bb206cc588839d134901d60178187169a001c94d897517d201a600180e5009b148c2bd841a805f000c003802f009a00663538018809b00f40018355000e0024745878f077a13dc8988c5d13fe1c64034402f80060d549688006803301ec1f09282801f001c00780190086022c3c78150801f000c007801980060064808819900ea00bc5778551002e2bfa017c00320221b04278804d08f62e0420c8c9100061b041af804d2502475403784f108f612bc5c0841900aa21f4808801700f227ac703857705062e8431383c90eaa25fc0ca82c90d8500660018199047e177c84a8003047e08bc00c802f00fd0066001823f045e0064017c1b3001202ec2aa89cd161e0304017408b8006024c0cc887d00aa2e0411180b908820452043c5d5000d01d60018055202201d400b830c80ff000c11f8acb15ca2b8c03a8aa101824624175402f82fe2c4200cc003047e08bc56589c115ca2b8c5508345222605fc4b98ae7178e030462b8ade800f001c03f802f0032022c5a6407f800624ac00c800700fe2d34043808b806e013a043c00300fe001c5a692f11e0e08f4006407f8006001c03f8019005a08fc05d407f803207740188a3680eb2b9c3488ae480930124565405580061aa48ea807f0c3e0152039c00301ae358408c402f8006001c19d82208033001c00c802f00e601d400380798aee0d144f54075800640445a640738006091c003402f800e00bc5a68013169a005e0018b810d82005a017c0070176000c003823f169900660038019005e00fc01d804e80e317044b1406994f20d3c56a404fa05215444f58049869e29ba01fc0030582247a017c00310fa0062015c0e7069e00ca00cc00907e2000a003c02b000e006407a80a7070900ae0cc8019803200ac017800720f6067a015c007092a00aa017c019005e001c015803f028e0b943c382050e66010c02488f112ea3b0c0198267070a0602024c733010213ec7948082807f12540018a01058e0602015c0070056006483d80d3007e15440418edb04e100fe00c802b000e41ec0278007005641ec074402b8032024c0178007009200fc06984f5005615440418edb105208145ae85c110d500fe02480190126070c0178007018a00fc0a382e520ce020c675820500f2022a024c019000e01a4027804900d3006400380a10189013e19b819e807b161c04d40198006001c353803d09e200643c387330fd20b1c053807502f21d6450085f1149e0a4c1f5818309be18a200cc0190dce001c043806900e22e140cc803d09e2419c039804f03d6001c33489eb0aee44748ac8fe705ca244483b898b130a233409488a5101218fc32086631c3e37843b782350169013e01e84f100e201a404380070032419c373804f0f42258c2e089eb22b2348c3c98afe809f06644f5857722b2013c7f3898b114a202465f8535074901ce3738b8503321bf404a807301621e6204ac61f0dfa1b9c4b185c1009f06644f591591fce348c04c4019800e00f4043809d00d201c45c2819909e21a9c8338019012213dc05b804e81233e0c001404f970a066427b89eb0aee013c8ac857b09c224444c182c919aa317200cc003007a001c8338087013a01a40388b85033213c430486a7015a3efc77586a100de079409f80ab003207ac048857b13d615dc88e9159012a0e2417290771aee33dc093863f0c82067433187f0812b27ac2bb911d22b20e2417288731316261446788af258d024600181a301ae189c04882db0eaa2e9c6b0812f02320c240b34091812a02442ad401992c6179c2f18ba725b20062056cb85033213dc05680b780e63664058d199131626144c18809178e3bec1d240ad89ee0664153804f800e27ac2bb804f0c4e06845d38755059224448ac404f8bce) (ReplayFast.packedGroup 6 0x1e3c012401f800e010c0cc801300161ac42c38245003e00043078c5d077a00e445040258002183c032400b8086001c009800b048a007c000860f1a36296c398401f8f1e005e00380430026002c1228323002e1ac42c3870b0332013c4398d15008e09ac4c585d30ea6229435c803f11ed005e003832300161c2c751804e80271754003832300b21c2a005c043000e002c203819900261ae412280270ba61ac42c380168017001c021804900261ae412280270ba613ec005836903321c2c30884070c62141c3c787090002183c0258dcd1c6216342c58999132e24cc5f4894d16fe008436e86db00b6218443f81b7090a236400f84290d26009432a404d808601242ca85970651005e025878f0015004e003800b03321c2c3088407048a004c3a980030099004e0288013002d014602180070016066420382450e62009c2c085c70f1e012a026c78f0e06183c37f40278baa002e003804300161d4c0268609064606643858407048a014401f86b900761ac472e80430092001c35c84f30c221a4c3188199048a090438588dd0646013c3628027043e345443987230bba262c4c68985076a23b48b288e705da1a244ab848b084a105a013c0070086012430886930c62091412086b911ba411c2cb8329004e17742ed8460804f012402180070c221a4c31882450482411c2cb832511c21ae4279804f0d8a17f44cc89970a2a24cc67188ed1e8a44bc176802709164712028c043000e1c2c308875311ba0f0c1c48703049a23dc37f88a3114a1c8c45888c7143e36ea005c0070086012402e86b1009a0914385832307860e240cc8611080e18c403086b909e602cc03b895900a223b44c285dd0bb622cc4cc8fe71a5e0dd46dc800b05561182030c00700860174358804d0e160c8c0278389033218442038631042e01dc14b878c80bb004c02640598f1a013a026c0070e160c8c026804e80af001c021875300c2003447b857b0b95013e0038043048a00043078d4c809b001c02183230e1609143988a4b0f19012e0038043048a1c243078d188093001c3944043800e050a004cdb10ed1001e003878b001100d602180348007093c0014047988e000a021c679000500f69788002807303e40014035a22a000a019cc2f000500be4d18002805703940014025804a0752008c1e50005003e1aa80028013003c00480110056027c833811c8057001c0078029001200cc05c86950126039c0cc8023037e25ec4a0802e80230024008800e805324ac00140098006003c0cc800706d224ac48b8023169a00242788087006a00a44f28a8115ba2bbc5598b2b040613d42c38695037e2fb48cc897512f60e7447589410f1e2cc44b390d513de1b2453940298006001c007800909e200d40438023122e24ac3228199005200f401540358006008c359892b01221a847df83a700de03847f681330382406c01a8fcd18d6031a01ac003074e36a47e6402b969a24b401580390aa200d409a8af6807b000c014808700121824007892b000e008c5a6891703320da4833892d005613d42c38039007a010c4cc8997133e23ec4528be911d6203c2588fcf1a5e3f243c780470d2a409c592815b13de0d4442388550092100c11a86af1f5501260ce817102d6308a023c8eb000e0da453c8a7b12ce4bac4f782e914f9010e001800f1256001c0118029007a00e404389170056161c496800909e218245a686b303320da47298bfd0f721c5c3c7918714161a5459281910e42213c230884900862644407836b0092011c4c24049827e3ee43d08f9c808f232c5b3819d11ca100c0bb82351f55010e7298fcf0de221d201ec06d14d100d6012858709ea001c1b4897512e6202447c8be911d62f1c2588fcf1d0e34bc7298285006900e649683c923021a54534402b94de1a5457340298006021c004800f1256001c0118b4d122e19140cc876f12ea25cc5f48bc70056198c01c8fcf1d0e00a42bb89eb0dce0a141e48e53013a2ff443a911c80732b2c5508daf15bd00ae0018199001e24ac0038023169a1dbc4b98b67178e021c48b86450a56419c0148acb14de2a845738e5307920d745bc87ab00ba1f8a014c0250ede25cc5e3897511d62fa447c8809000e0da427a858709623f3c74382850052394c697802b006b2ff443a8943008e127424c851d1d6a02bc068402b8ede25d45f48d2f12e62f1c7298fcf1d0e0a1427a858711f212c4475800706d20f2c8c087ab00b100a6012897517d23f3c743828509ea161c47c84b112e62f1c4758809000e0da454f8ad5009a209c1ae87ab00ae176423088bb074500260078917212a00240018029001e24ac48b802b14de1a548338ae68057000c014800f1256155453a8695069500a6001800f122e001c2ea803d1256008c5a681990ede2fb48cc897512e60a1447c8be9178e0afc27a8555096206cc18c8e530bae21d43c791308047000c7df82ba801f008c01a80d30332010c007802b00663b0c4b98bc712ea024c0d480e7005200e4111814717fa1eec0248e53023a174c83380b9141e18c43f1835b00ce14c2024c02b00663b0c01c897b12820124833819e80931e340ed4039800e012c0cf40358332008c021800f005600cc7618973178e25ec4a080930352001c2ea802900ea088c77d808320ce00be3c781da8053000c00385d50332008c021800f0056))) (q (q (ReplayFast.packedGroup 5 0x175404e83230c3e01c4691400f800e010c00586a7001e00640c7807b064606840398d4d08aa3e32006c00b0d4e001405486a4800b002c83d80050f16001400583850086001c0028787107a0004384808100161cc407a80630b02262c4998053001a01dc8338088801b001c021802b080e00f4007802f038a063c3478ce6800b001c02180490e16101c122819900621d4c00880a1001a0da403a87031142093400986b91b5e26644cb88a517d225348138b7f004221fc00a8709000220f41b38ceb0b1a162c174832f064a04b4002807d0ed100563c7800c8027419c005400d800e010c0248011014200c40cc82450e16101c19183890786004c3818077049a003435c85d319d636bc68a8d230c6618d431b89970dea22c400d400d80860f0c00690331e35004e01d80118086001c122870b0e62004c00a85810b8e005c38180111aa5005e0098019001500562ea8013800e010c39882450e160c8c5258043000e00c4009824d0e060914385832307860e240cc808d1fce494c4c2827512d1004e003804306461cc4122870b062e11f468a8d230b020232008c78f0081002e003800b0102004c35c84fb0e1618443c3870900221c0c00a875301b6298a00ac029002d004600b800b00221fa43c58014802f001c00580130d7200443c38407002e00b400380810d621c2c308870900021d4c531804300921a4c2c384fb0c720e243cf898b131a26144998ce3119e20b4465916514322dc473182ed0455005e00380430016020400986b909f6004438586110f0e1c2431c800100761e2c4ac8323130a0e2400e879e8027010c003870b001600443c58323071218443c387090c72000404080130d620d3427a89851f862562009c00b00221fa42f5805f095200ac69b92e7045200cc04280de8023005c0988007001602043c3870900021c2c39880f50026009400f87030d6214ac00b8611004e1acc2e0822900223efc01a4025806e002a00bc00700161e1c000873101ea0204384870b002e0092013c043009218e40b082e905ce13d42c08799131a254409e898f124e2614465898b19c6355c2c284850a0a236c3fa84490e3a082433e4017800e002c39880170d6200dc2a740258f16007e003804300921c0c30885810f3226344a8813d130a232c4578639064601dc4ac8389077e41dc1ba812504b2097412d806a802f010c024800700161e1c00080810c221c24398858101ea1e644c68951027a261446584070c721e2c19180130d7225a412984fb18761cfc2429165024e04a438e89568027001c385800b0f160c8c398803100ad002e0038043048a004c00b800b0d62066400f86b90ba6) (ReplayFast.packedGroup 3 0x2f9c034826a8013010c00380050026020400686090e16091400580550ea601a4007824d0022001c0218049107a1c2445087030d621ae427981990e1609142038009084a145462e8d5319ee1c8438f85dd008900260038043107a1c2445087030d7206643858245080e00241b38d53131614d449988a52602193a004c0070086012445087030d72066438586b10b2a165c00a864f0caa08cc0e78239009a0c9442880091332267c452880f053e0c9a004c00703321c2c122800904490056003804311421ae40cc870b048a24bc49c8bc7101e08945fe8db106d61c8402684608023001c021800b00aa13c43858081048a)) (q (ReplayFast.packedGroup 2 0x2c37e80470139002602180070006002c34e80911f7e01bc00684f1048a1c2c2ea802912c60c8c2e08d230dce02740004003801a002c1c2800700860014005800d0006002435882450332228400986b90a3e01540344003800e000c008870b000a002c3528385001e0912008c043000e1c2c002800b0082) (ReplayFast.packedGroup 1 0x16000400180a70019000602180070e16001435880090b0e091400986b90ba6345419181990006003c000851f00462282007c00d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458747 : (runProg 6 (evenMask 217) (s2458747,get4 s2458747 0) p2458747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h76 h96 h100 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458747 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,(R Z3954 u96 96),Z905,Z905⟩,Z1611,Z2431⟩,⟨⟨(R u7 Z297 7),Z3525,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1074 6),Z4047,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1864,Z2639⟩,⟨⟨Z512,Z3718,Z512,Z512⟩,⟨(R Z1292 u58 58),Z4132,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u57 Z2081 57),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z717 71),Z3866,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2332,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z3974,Z939,Z939⟩,Z1693,Z2471⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3572,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1116 7),Z4066,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1926,(R u100 Z2676 100)⟩,⟨⟨Z580,Z3756,Z580,Z580⟩,⟨(R Z1344 u59 59),Z4151,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2821⟩,⟨⟨(R u76 Z772 76),Z3895,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1500,Z2358,(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3424,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z3994,Z976,Z976⟩,Z1746,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z396 65),Z3613,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1153 71),Z4084,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1974 7),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u6 Z635 6),Z3789,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1379,(R Z2196 u59 59),Z2850⟩,⟨⟨(R u65 Z830 65),Z3917,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,Z2382,Z3245⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3495,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z4012,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1789,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u76 Z459 76),Z3661,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1225 57),Z4114,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z2034 u36 36) u56 56),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3825,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,Z2281,(R u57 Z2928 57)⟩,⟨⟨Z876,Z3935,Z876,Z876⟩,Z1572,Z2409,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3333,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z916,Z3960,Z916,Z916⟩,(R u1 Z1644 1),Z2435⟩,⟨⟨(R u71 Z303 71),Z3546,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4052,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1875 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z526,Z3725,Z526,Z526⟩,⟨Z1306,Z4137,Z1306,Z1306⟩,(R u44 Z2118 44),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z726 71),Z3875,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,Z2336,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3384,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z948,Z3978,Z948,Z948⟩,(R Z1715 u36 36),(R Z2484 u108 108)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3578,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1124 7),Z4070,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1944 70),(R u120 Z2680 120)⟩,⟨⟨Z599,Z3763,Z599,Z599⟩,⟨(R Z1348 u59 59),Z4156,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R (R Z2169 u108 108) u122 122),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z795 1),Z3901,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,Z2362,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3443,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z985,Z3998,Z985,Z985⟩,(R Z1768 u36 36),Z2545⟩,⟨⟨Z421,Z3619,Z421,Z421⟩,⟨Z1163,Z4089,Z1163,Z1163⟩,Z1979,Z2703⟩,⟨⟨(R u6 Z644 6),Z3795,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1386,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u120 Z2890 120)⟩,⟨⟨Z849,Z3921,Z849,Z849⟩,Z1541,Z2386,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3505,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1051 u69 69),Z4033,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1829 100),Z2594⟩,⟨⟨Z472,Z3675,Z472,Z472⟩,⟨(R u57 Z1232 57),Z4118,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u120 Z2045 120),Z2758⟩,⟨⟨Z686,Z3837,Z686,Z686⟩,Z1428,Z2289,Z3070⟩,⟨⟨Z884,Z3939,Z884,Z884⟩,Z1579,Z2413,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3341,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z3964,Z925,Z925⟩,(R u1 Z1655 1),(R u44 Z2442 44)⟩,⟨⟨(R u71 Z311 71),Z3553,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),Z4056,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1903 u69 69),Z2649⟩,⟨⟨(R u76 Z559 76),Z3733,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4141,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2124,Z2796⟩,⟨⟨(R u71 Z732 71),Z3879,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,Z2343,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3390,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z3984,Z952,Z952⟩,(R u100 Z1722 100),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z376 1),Z3591,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1130 7),Z4075,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1951 70),(R u120 Z2684 120)⟩,⟨⟨Z610,Z3776,Z610,Z610⟩,⟨(R (R Z1370 u89 89) u123 123),Z4161,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u44 Z2174 44),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z804 1),Z3907,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,Z2369,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3470,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1001,Z4002,Z1001,Z1001⟩,(R u100 Z1773 100),(R Z2563 u58 58)⟩,⟨⟨(R Z442 u12 12),Z3627,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R Z1186 u56 56),(R Z4094 u96 96),(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u71 Z1997 71),Z2710⟩,⟨⟨(R u6 Z651 6),Z3806,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1400 u12 12),(R u44 Z2226 44),(R u120 Z2906 120)⟩,⟨⟨Z860,Z3925,Z860,Z860⟩,Z1546,Z2393,Z3268⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3510,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,Z4038,Z1057,Z1057⟩,(R u100 Z1841 100),Z2607⟩,⟨⟨(R Z495 u12 12),Z3697,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1269,Z4123,Z1269,Z1269⟩,(R u120 (R u100 Z2054 100) 120),Z2762⟩,⟨⟨(R u7 Z695 7),Z3854,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1434,(R Z2300 u61 61),Z3096⟩,⟨⟨Z894,Z3946,Z894,Z894⟩,(R Z1584 u96 96),Z2418,(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z3968,Z931,Z931⟩,(R u65 Z1670 65),Z2463⟩,⟨⟨Z315,Z3564,Z315,Z315⟩,⟨(R u70 Z1103 70),Z4061,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1915 6),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3741,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨Z1323,Z4146,Z1323,Z1323⟩,(R u44 Z2132 44),Z2817⟩,⟨⟨Z755,Z3883,Z755,Z755⟩,Z1494,Z2351,(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨Z88,Z3415,Z88,Z88⟩,⟨Z964,Z3988,Z964,Z964⟩,(R u100 Z1731 100),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z383 1),Z3598,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1146 71),Z4080,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1967 7),Z2688⟩,⟨⟨Z619,Z3783,Z619,Z619⟩,(R (R Z1374 u89 89) u123 123),Z2181,(R u120 Z2840 120)⟩,⟨⟨(R u1 Z811 1),Z3911,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1531 u96 96),Z2377,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3483,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1013,Z4006,Z1013,Z1013⟩,(R u100 Z1778 100),Z2579⟩,⟨⟨(R u76 Z451 76),Z3641,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u120 Z1202 120),(R Z4099 u96 96),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u71 Z2004 71),Z2719⟩,⟨⟨(R u70 Z668 70),Z3817,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u76 Z1409 76),(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u120 Z2910 120)⟩,⟨⟨Z870,Z3929,Z870,Z870⟩,Z1552,Z2398,Z3276⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3519,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1067 6),Z4042,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R u100 Z1850 100) u108 108),(R Z2618 u59 59)⟩,⟨⟨(R u76 Z504 76),Z3708,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1275,Z4127,Z1275,Z1275⟩,(R u57 Z2074 57),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z703 7),Z3861,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1452 u61 61),(R Z2324 u105 105),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z898,Z3950,Z898,Z898⟩,Z1601,Z2425,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z3957,Z907,Z907⟩,Z1612,Z2432⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3531,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1076 6),Z4048,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1866,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z513,Z3719,Z513,Z513⟩,⟨(R Z1293 u58 58),Z4133,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u57 Z2083 57),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z720 71),Z3868,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,Z2333,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z3975,Z942,Z942⟩,Z1699,Z2477⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3574,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1118 7),Z4067,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1935 70),Z2677⟩,⟨⟨Z587,Z3757,Z587,Z587⟩,⟨(R Z1345 u59 59),Z4152,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2823⟩,⟨⟨(R u76 Z778 76),Z3896,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1502,Z2359,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3425,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z3995,Z977,Z977⟩,Z1758,Z2511⟩,⟨⟨(R u65 Z399 65),Z3614,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1155 71),Z4085,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1976 7),(R u100 Z2693 100)⟩,⟨⟨(R u6 Z638 6),Z3791,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1380,Z2214,Z2858⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3918,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1538,Z2383,Z3247⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3498,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1031,Z4013,Z1031,Z1031⟩,Z1798,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u76 Z460 76),Z3663,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u57 Z1226 57),Z4115,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z2038 100),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3830,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u76 Z1417 76),Z2283,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z878,Z3936,Z878,Z878⟩,Z1573,Z2410,(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3335,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,Z3961,Z919,Z919⟩,(R u1 Z1647 1),(R u44 Z2436 44)⟩,⟨⟨(R u71 Z308 71),Z3547,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4053,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1876 u5 5),(R Z2645 u123 123)⟩,⟨⟨(R u76 Z554 76),Z3727,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1312,Z4138,Z1312,Z1312⟩,(R u44 Z2119 44),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z727 71),Z3876,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,Z2337,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3385,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z949,Z3981,Z949,Z949⟩,(R Z1716 u36 36),Z2485⟩,⟨⟨Z368,Z3579,Z368,Z368⟩,⟨(R u7 Z1126 7),Z4071,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1946 70),(R u100 Z2681 100)⟩,⟨⟨(R Z601 u5 5),Z3773,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1353,Z4157,Z1353,Z1353⟩,Z2170,(R u120 Z2833 120)⟩,⟨⟨(R u1 Z798 1),Z3902,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,Z2366,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3445,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z988,Z3999,Z988,Z988⟩,(R Z1769 u36 36),Z2548⟩,⟨⟨Z427,Z3620,Z427,Z427⟩,⟨Z1164,(R Z4091 u96 96),Z1164,Z1164⟩,(R u71 Z1991 71),Z2704⟩,⟨⟨(R u6 Z647 6),Z3801,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1388,(R (R Z2221 u108 108) u123 123),(R u120 Z2899 120)⟩,⟨⟨Z854,Z3922,Z854,Z854⟩,Z1543,Z2388,Z3264⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3506,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1053 u69 69),Z4034,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1832 100),Z2595⟩,⟨⟨Z474,Z3686,Z474,Z474⟩,⟨(R u57 Z1234 57),Z4120,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z2048 100),Z2759⟩,⟨⟨(R u7 Z688 7),Z3839,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1429,Z2294,(R u44 Z3071 44)⟩,⟨⟨Z886,Z3941,Z886,Z886⟩,(R Z1581 u96 96),Z2414,(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z3965,Z926,Z926⟩,(R u1 Z1658 1),(R u44 Z2446 44)⟩,⟨⟨(R u71 Z312 71),Z3555,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1099 70),Z4057,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1909 6),Z2651⟩,⟨⟨(R u76 Z567 76),Z3735,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4142,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2126,Z2797⟩,⟨⟨Z735,Z3880,Z735,Z735⟩,Z1491,Z2345,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3408,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z955,Z3985,Z955,Z955⟩,Z1725,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z377 1),Z3593,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1139 71),Z4076,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1952,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z612,Z3778,Z612,Z612⟩,⟨(R (R Z1371 u89 89) u123 123),Z4165,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u44 Z2175 44),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z806 1),Z3908,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1528 u96 96),Z2371,Z3211⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3471,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,Z4003,Z1002,Z1002⟩,(R u100 Z1774 100),(R Z2565 u58 58)⟩,⟨⟨(R Z443 u12 12),Z3629,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R Z1187 u56 56),(R Z4095 u96 96),(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u71 Z2000 71),Z2712⟩,⟨⟨(R u6 Z653 6),Z3810,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1403,(R u44 Z2229 44),(R u120 Z2907 120)⟩,⟨⟨Z863,Z3926,Z863,Z863⟩,Z1547,Z2394,Z3270⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3512,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1060 6),Z4039,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R u100 Z1846 100) u108 108),Z2613⟩,⟨⟨(R Z496 u12 12),Z3701,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1270,Z4124,Z1270,Z1270⟩,(R u57 Z2067 57),Z2770⟩,⟨⟨(R u7 Z697 7),Z3858,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1436,(R Z2301 u61 61),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z895,Z3947,Z895,Z895⟩,(R Z1585 u96 96),Z2419,(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z3969,Z933,Z933⟩,(R u65 Z1673 65),Z2464⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3566,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1105,Z4062,Z1105,Z1105⟩,(R u6 Z1923 6),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3746,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨Z1333,Z4147,Z1333,Z1333⟩,Z2135,Z2818⟩,⟨⟨(R Z760 u12 12),Z3884,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1496,Z2355,(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3417,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,(R Z3989 u96 96),Z972,Z972⟩,(R u100 Z1733 100),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z385 1),Z3599,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1148 71),Z4081,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1968 7),(R u100 Z2689 100)⟩,⟨⟨(R Z627 u69 69),Z3784,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,Z2183,(R u120 Z2841 120)⟩,⟨⟨Z814,Z3912,Z814,Z814⟩,(R Z1533 u96 96),Z2379,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3488,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z4009,Z1019,Z1019⟩,(R u100 Z1780 100),Z2583⟩,⟨⟨Z453,Z3644,Z453,Z453⟩,⟨(R Z1210 u96 96),(R Z4100 u96 96),(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z2005,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3818,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1410,Z2276,(R u120 Z2911 120)⟩,⟨⟨Z872,Z3930,Z872,Z872⟩,Z1553,Z2399,Z3277⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3521,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1069 6),Z4043,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R u100 Z1851 100) u108 108),(R Z2619 u59 59)⟩,⟨⟨(R u76 Z506 76),Z3710,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1277,Z4129,Z1277,Z1277⟩,(R u57 Z2076 57),(R Z2779 u56 56)⟩,⟨⟨(R u7 Z704 7),Z3862,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1453 u61 61),Z2329,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z900,Z3951,Z900,Z900⟩,Z1608,Z2427,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,Z3958,Z911,Z911⟩,Z1613,Z2433⟩,⟨⟨(R u71 Z301 71),Z3534,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1077 6),Z4049,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1869,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z516,Z3721,Z516,Z516⟩,⟨(R Z1294 u58 58),Z4134,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2086,Z2786⟩,⟨⟨(R u71 Z721 71),Z3873,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,Z2334,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z3976,Z945,Z945⟩,Z1701,(R Z2482 u108 108)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3575,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1120 7),Z4068,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1938 70),(R u120 Z2678 120)⟩,⟨⟨Z590,Z3759,Z590,Z590⟩,⟨(R Z1346 u59 59),Z4153,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2824⟩,⟨⟨(R Z789 u96 96),Z3897,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1505,Z2360,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3427,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z3996,Z979,Z979⟩,Z1760,Z2541⟩,⟨⟨(R u65 Z405 65),Z3615,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z4087,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1977 7),Z2700⟩,⟨⟨(R u6 Z641 6),Z3792,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1382,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u120 Z2887 120)⟩,⟨⟨Z845,Z3919,Z845,Z845⟩,Z1539,Z2384,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3500,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1037,Z4014,Z1037,Z1037⟩,(R u100 Z1826 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u76 Z463 76),Z3668,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1229 57),Z4116,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z2042 100),(R Z2749 u113 113)⟩,⟨⟨(R u70 Z679 70),Z3833,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u76 Z1421 76),Z2285,Z3052⟩,⟨⟨Z880,Z3937,Z880,Z880⟩,Z1575,Z2411,(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,Z3962,Z921,Z921⟩,(R u1 Z1649 1),Z2439⟩,⟨⟨(R u71 Z309 71),Z3548,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4054,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1900 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u76 Z555 76),Z3729,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4139,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u44 Z2121 44),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z729 71),Z3877,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,Z2339,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3386,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z950,Z3982,Z950,Z950⟩,(R Z1717 u36 36),(R Z2486 u108 108)⟩,⟨⟨(R u1 Z370 1),Z3582,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1127 7),Z4072,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1949 70),Z2682⟩,⟨⟨(R Z602 u5 5),Z3774,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1356,Z4159,Z1356,Z1356⟩,(R u44 Z2171 44),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z800 1),Z3905,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1516,Z2367,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3446,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z999,Z4000,Z999,Z999⟩,(R Z1770 u36 36),Z2554⟩,⟨⟨Z431,Z3623,Z431,Z431⟩,⟨Z1168,(R Z4092 u96 96),Z1168,Z1168⟩,(R u71 Z1993 71),Z2706⟩,⟨⟨(R u6 Z648 6),Z3803,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R (R Z2222 u105 105) u123 123),(R u120 Z2902 120)⟩,⟨⟨Z856,Z3923,Z856,Z856⟩,Z1544,Z2390,Z3265⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3508,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1055 u69 69),(R Z4035 u96 96),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1835 100),Z2598⟩,⟨⟨Z490,Z3689,Z490,Z490⟩,⟨(R u57 Z1235 57),Z4121,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u120 (R u100 Z2049 100) 120),Z2760⟩,⟨⟨(R u7 Z691 7),Z3840,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1430,(R Z2297 u61 61),(R u44 Z3072 44)⟩,⟨⟨Z889,Z3942,Z889,Z889⟩,(R Z1582 u96 96),Z2415,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z3966,Z928,Z928⟩,(R u1 Z1659 1),(R u44 Z2448 44)⟩,⟨⟨(R u71 Z313 71),Z3559,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),Z4058,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1912 6),Z2656⟩,⟨⟨(R u76 Z574 76),Z3737,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1321 u122 122),Z4144,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u44 Z2128 44),Z2804⟩,⟨⟨Z739,Z3881,Z739,Z739⟩,Z1492,Z2346,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3412,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z958,Z3986,Z958,Z958⟩,Z1727,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z379 1),Z3595,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1142 71),(R Z4077 u96 96),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1958,(R u120 Z2686 120)⟩,⟨⟨Z613,Z3780,Z613,Z613⟩,⟨(R (R Z1372 u89 89) u123 123),Z4166,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u44 Z2177 44),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z808 1),Z3909,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1529 u96 96),Z2372,Z3231⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3472,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z4004,Z1003,Z1003⟩,(R u100 Z1775 100),(R Z2566 u58 58)⟩,⟨⟨(R u76 Z448 76),Z3632,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u120 Z1193 120),(R Z4096 u96 96),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u71 Z2002 71),Z2713⟩,⟨⟨(R u70 Z661 70),Z3811,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u76 Z1404 76),(R u44 Z2235 44),(R u120 Z2908 120)⟩,⟨⟨Z866,Z3927,Z866,Z866⟩,Z1549,Z2395,Z3271⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3515,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z4040,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R u100 Z1847 100) u108 108),(R Z2615 u59 59)⟩,⟨⟨(R u76 Z501 76),Z3703,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1271,Z4125,Z1271,Z1271⟩,(R u57 Z2070 57),Z2771⟩,⟨⟨(R u7 Z700 7),Z3859,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1450 u61 61),(R Z2302 u61 61),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z896,Z3948,Z896,Z896⟩,Z1589,Z2420,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z3970,Z935,Z935⟩,(R u65 Z1679 65),Z2469⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3568,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1110,Z4063,Z1110,Z1110⟩,(R u6 Z1924 6),(R u120 Z2674 120)⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3749,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨Z1336,Z4148,Z1336,Z1336⟩,(R Z2142 u58 58),Z2819⟩,⟨⟨(R Z761 u12 12),Z3885,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1497,Z2356,(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3418,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R Z3990 u96 96),Z973,Z973⟩,Z1736,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z386 1),Z3602,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1150 71),Z4082,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1971 7),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R Z628 u69 69),Z3786,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1376,Z2185,Z2845⟩,⟨⟨(R u65 Z821 65),(R Z3913 u96 96),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2380,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3489,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,Z4010,Z1022,Z1022⟩,Z1784,Z2586⟩,⟨⟨Z454,Z3645,Z454,Z454⟩,⟨(R u57 Z1220 57),(R Z4101 u96 96),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2011,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3823,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u76 Z1411 76),Z2278,(R u57 Z2926 57)⟩,⟨⟨Z873,Z3933,Z873,Z873⟩,Z1555,Z2401,Z3280⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3522,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),Z4045,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1858,(R Z2620 u59 59)⟩,⟨⟨(R u76 Z507 76),Z3713,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1286,Z4130,Z1286,Z1286⟩,(R u57 Z2078 57),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z706 7),Z3863,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1454 u61 61),Z2330,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z902,Z3952,Z902,Z902⟩,Z1609,Z2429,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3331,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,Z3959,Z913,Z913⟩,Z1640,Z2434⟩,⟨⟨(R u71 Z302 71),Z3545,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1079,(R Z4050 u96 96),Z1079,Z1079⟩,(R Z1874 u5 5),(R Z2643 u113 113)⟩,⟨⟨Z519,Z3722,Z519,Z519⟩,⟨(R Z1295 u58 58),Z4135,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2117,(R u120 Z2790 120)⟩,⟨⟨(R u71 Z723 71),Z3874,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1484,Z2335,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨Z947,Z3977,Z947,Z947⟩,Z1710,(R Z2483 u108 108)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3577,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1122 7),Z4069,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1940 70),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z596,Z3762,Z596,Z596⟩,⟨(R Z1347 u59 59),Z4155,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R (R Z2168 u105 105) u122 122),(R Z2829 u56 56)⟩,⟨⟨Z792,Z3900,Z792,Z792⟩,Z1512,Z2361,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z984,Z3997,Z984,Z984⟩,Z1763,Z2542⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3616,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1158,Z4088,Z1158,Z1158⟩,(R u7 Z1978 7),Z2701⟩,⟨⟨(R u6 Z642 6),Z3794,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1384,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u120 Z2888 120)⟩,⟨⟨Z847,Z3920,Z847,Z847⟩,Z1540,Z2385,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3501,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1043,Z4032,Z1043,Z1043⟩,(R u100 Z1828 100),(R Z2593 u122 122)⟩,⟨⟨Z466,Z3670,Z466,Z466⟩,⟨(R u57 Z1231 57),Z4117,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u120 (R u100 Z2043 100) 120),Z2753⟩,⟨⟨Z682,Z3835,Z682,Z682⟩,(R Z1423 u96 96),Z2287,(R u44 Z3069 44)⟩,⟨⟨Z882,Z3938,Z882,Z882⟩,Z1578,Z2412,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,Z3963,Z924,Z924⟩,(R u1 Z1653 1),(R u44 Z2440 44)⟩,⟨⟨(R u71 Z310 71),Z3550,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1095 70),Z4055,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1901 u69 69),Z2647⟩,⟨⟨(R u76 Z556 76),Z3732,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4140,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2122,(R u120 Z2794 120)⟩,⟨⟨(R u71 Z730 71),Z3878,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,Z2341,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3388,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z3983,Z951,Z951⟩,(R u100 Z1721 100),(R Z2487 u108 108)⟩,⟨⟨(R u1 Z373 1),Z3589,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1129 7),Z4074,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1950 70),(R u100 Z2683 100)⟩,⟨⟨Z607,Z3775,Z607,Z607⟩,⟨Z1365,Z4160,Z1365,Z1365⟩,(R u44 Z2172 44),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z802 1),Z3906,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,Z2368,Z3198⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3469,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1000,Z4001,Z1000,Z1000⟩,(R Z1771 u36 36),(R Z2562 u58 58)⟩,⟨⟨Z440,Z3625,Z440,Z440⟩,⟨Z1174,(R Z4093 u96 96),Z1174,Z1174⟩,(R u71 Z1994 71),Z2707⟩,⟨⟨(R u6 Z650 6),Z3805,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1393,(R u44 Z2224 44),(R u120 Z2903 120)⟩,⟨⟨Z858,Z3924,Z858,Z858⟩,Z1545,Z2392,Z3267⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3509,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1056 u69 69),Z4037,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1837 100),Z2601⟩,⟨⟨Z493,Z3690,Z493,Z493⟩,⟨Z1237,Z4122,Z1237,Z1237⟩,(R u120 Z2051 120),Z2761⟩,⟨⟨(R u7 Z694 7),Z3841,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1431,(R Z2299 u61 61),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z892,Z3945,Z892,Z892⟩,(R Z1583 u96 96),Z2416,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z3967,Z929,Z929⟩,Z1661,Z2459⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3563,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1102 70),Z4060,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1914 6),Z2662⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3739,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨Z1322,Z4145,Z1322,Z1322⟩,(R u44 Z2130 44),Z2806⟩,⟨⟨Z749,Z3882,Z749,Z749⟩,Z1493,Z2348,Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3413,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z960,Z3987,Z960,Z960⟩,(R u100 Z1730 100),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z382 1),Z3596,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1144 71),Z4079,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1962 7),(R u100 Z2687 100)⟩,⟨⟨Z618,Z3782,Z618,Z618⟩,⟨(R Z1373 u123 123),Z4167,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u44 Z2179 44),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z809 1),Z3910,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1530 u96 96),Z2374,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3477,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z4005,Z1004,Z1004⟩,(R u100 Z1777 100),(R Z2567 u58 58)⟩,⟨⟨(R u76 Z450 76),Z3633,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u120 Z1196 120),(R Z4097 u96 96),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u71 Z2003 71),Z2716⟩,⟨⟨(R u70 Z664 70),Z3816,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1405,(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u120 Z2909 120)⟩,⟨⟨Z868,Z3928,Z868,Z868⟩,Z1550,Z2396,Z3274⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3517,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1065 6),Z4041,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R u100 Z1849 100) u108 108),(R Z2616 u59 59)⟩,⟨⟨(R u76 Z503 76),Z3707,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1274,Z4126,Z1274,Z1274⟩,(R u57 Z2072 57),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z701 7),Z3860,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1451 u61 61),(R u125 Z2305 125),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z897,Z3949,Z897,Z897⟩,Z1590,Z2421,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z3973,Z937,Z937⟩,(R (R Z1687 u105 105) u113 113),Z2470⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3570,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1113 7),(R Z4064 u96 96),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1925 6),Z2675⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3754,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨Z1343,Z4150,Z1343,Z1343⟩,Z2161,Z2820⟩,⟨⟨Z769,Z3886,Z769,Z769⟩,Z1499,Z2357,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3422,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z975,Z3993,Z975,Z975⟩,Z1744,(R u57 Z2505 57)⟩,⟨⟨Z391,Z3610,Z391,Z391⟩,⟨(R u71 Z1152 71),Z4083,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1973 7),(R u120 Z2691 120)⟩,⟨⟨Z633,Z3787,Z633,Z633⟩,Z1377,Z2188,Z2849⟩,⟨⟨(R u65 Z824 65),(R Z3914 u96 96),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1535,Z2381,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3491,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z4011,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1786,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z457,Z3651,Z457,Z457⟩,⟨(R u57 Z1223 57),Z4113,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2013,(R Z2724 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3824,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u76 Z1415 76),Z2280,(R u57 Z2927 57)⟩,⟨⟨Z875,Z3934,Z875,Z875⟩,Z1571,Z2404,Z3283⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3524,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1073 6),Z4046,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1860,Z2627⟩,⟨⟨(R u76 Z510 76),Z3716,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R Z1291 u58 58),Z4131,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u57 Z2080 57),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z714 71),Z3864,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1475 u89 89),Z2331,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z903,(R Z3953 u96 96),Z903,Z903⟩,Z1610,Z2430,Z3323⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458747 ok2458747)
