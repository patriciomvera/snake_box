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
private def s2457890 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260687) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 15435874321) (lf 127005875364007) (lf 127005875364007)) (lf 11953868503918561476612) (lf 6778806307)) (node (node (lf 647199) (lf 3309885) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 139652204838996) (lf 7449485359) (lf 7449485359)) (lf 14027432133) (lf 16712016041)) (node (node (lf 10805764233) (lf 3309929) (lf 10805764233) (lf 10805764233)) (lf 104465954168998) (lf 120960574849172) (lf 140203773452463)) (node (node (lf 10805829789) (lf 14362386518) (lf 10805829789) (lf 10805829789)) (lf 16980091037) (lf 139103322218653) (lf 70927023726655))) (node (node (node (lf 1335443) (lf 3277089) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 123156577386536) (lf 128104447402149) (lf 128104447402149)) (lf 12027664488512300269574) (lf 13134568226422339960868)) (node (node (lf 1187977) (lf 3293515) (lf 1187977) (lf 1187977)) (node (lf 8781505959783715651750) (lf 125359358771296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449862223) (lf 13355929156955920744490)) (node (node (lf 102814874558611) (lf 3424627) (lf 102814874558611) (lf 102814874558611)) (lf 1515703) (lf 122060220711062) (lf 15638077617)) (node (node (lf 87650737709102135901454371) (lf 17046741118) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325179) (lf 69825498701855) (lf 70927023841377))) (node (node (node (lf 581639) (lf 3522857) (lf 581639) (lf 581639)) (node (lf 96218878664867) (lf 136351522422836) (lf 96218878664867) (lf 96218878664867)) (lf 15637995657) (lf 13208364209916567371814)) (node (node (lf 29139004465171) (lf 3408215) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 138554169589866) (lf 3959873587) (lf 3959873587)) (lf 14027448525) (lf 15906726093)) (node (node (lf 10537361557) (lf 3416479) (lf 10537361557) (lf 10537361557)) (lf 34638710399019) (lf 12765561280206010400794) (lf 17181909224)) (node (node (lf 125905424130211) (lf 15033171975) (lf 125905424130211) (lf 125905424130211)) (lf 12819243169) (lf 122610245099727) (lf 2105593))) (node (node (node (lf 1417361) (lf 3522869) (lf 1417361) (lf 1417361)) (node (lf 4094009381) (lf 119859250413626) (lf 4094009381) (lf 4094009381)) (lf 129207314784459) (lf 1621361843598311524)) (node (node (lf 47832446984211) (lf 3514795) (lf 47832446984211) (lf 47832446984211)) (lf 11363464594523139899412) (lf 6107586579) (lf 69826438324271)) (node (node (lf 4228112407) (lf 57349) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 68725987057741) (lf 1144052859522465978)) (node (node (lf 56628003282983) (lf 12080021521) (lf 56628003282983) (lf 56628003282983)) (lf 1597507) (lf 6510321745) (lf 3547567)))) (node (node (node (node (lf 286727) (lf 3195157) (lf 286727) (lf 286727)) (node (lf 8486322024707295297670) (lf 16643981329) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14295802051) (lf 7181459523)) (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (lf 15906480325) (lf 61030211084387)) (node (node (lf 101165808402580) (lf 3457387) (lf 101165808402580) (lf 101165808402580)) (lf 104465886920854) (lf 6376054855) (lf 16040960209)) (node (node (lf 15100813471) (lf 15033475168) (lf 15100813471) (lf 15100813471)) (lf 34638576148511) (lf 8265136760400524181660) (lf 1720445434923302974))) (node (node (node (lf 1089541) (lf 3522851) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 136350717116456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14430036163) (lf 130307497435301)) (node (node (lf 1543675923) (lf 3490127) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 138553498501216) (lf 11879702701) (lf 11879702701)) (lf 16040730831) (lf 68726792478821)) (node (node (lf 981871590655615122) (lf 3252619) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622839) (lf 8120967253) (lf 1153052362329948336)) (node (node (lf 93469629776035) (lf 11274616839) (lf 93469629776035) (lf 93469629776035)) (lf 17114325167) (lf 69825364418639) (lf 1729453183732744288))) (node (node (node (lf 1630343) (lf 3260715) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 116560447045686) (lf 129204361715875) (lf 129204361715875)) (lf 114362498449544) (lf 131407277777063)) (node (node (lf 10537312403) (lf 3539287) (lf 10537312403) (lf 10537312403)) (node (lf 3959840787) (lf 139654889193596) (lf 3959840787) (lf 3959840787)) (lf 15101206733) (lf 15906676941)) (node (node (lf 12684894365) (lf 3539325) (lf 12684894365) (lf 12684894365)) (lf 34638576115739) (lf 999920078253801626) (lf 140754200363192)) (node (node (lf 125905692598437) (lf 15435874311) (lf 125905692598437) (lf 125905692598437)) (lf 12685090977) (lf 140202699579551) (lf 3187075))) (node (node (node (lf 1679493) (lf 3473719) (lf 1679493) (lf 1679493)) (node (lf 11879686315) (lf 128655343566906) (lf 11879686315) (lf 11879686315)) (lf 5436448843) (lf 16712016103)) (node (node (lf 10671546515) (lf 3391845) (lf 10671546515) (lf 10671546515)) (lf 103366442524820) (lf 5704933397) (lf 13503584176538449985582)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 11658617006051033448476) (lf 105180088500219139439820828) (lf 68726792364093)) (node (node (lf 88858040197222780681601030) (lf 12482723857) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5570617411) (lf 123710025113761) (lf 3227913)))) (node (node (node (node (lf 548899) (lf 3227927) (lf 548899) (lf 548899)) (node (lf 57728185999397) (lf 17046683665) (lf 57728185999397) (lf 57728185999397)) (lf 14295867589) (lf 59930430972003)) (node (node (lf 1433759) (lf 3227973) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 139652339056726) (lf 12819243183) (lf 12819243183)) (lf 5436465227) (lf 59930565173291)) (node (node (lf 1269787) (lf 3342701) (lf 1269787) (lf 1269787)) (lf 66524279136297) (lf 52232641470487) (lf 16040730801)) (node (node (lf 1335331) (lf 15436128358) (lf 1335331) (lf 1335331)) (lf 69823216672815) (lf 9298167940976408625308) (lf 141304358756543))) (node (node (node (lf 565253) (lf 3211559) (lf 565253) (lf 565253)) (node (lf 8560118009301034107016) (lf 102266661453876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15503909063) (lf 129757741613220)) (node (node (lf 5570224147) (lf 3227987) (lf 5570224147) (lf 5570224147)) (node (lf 11879686313) (lf 136354743648356) (lf 11879686313) (lf 11879686313)) (lf 14966972615) (lf 68726792478765)) (node (node (lf 6241361947) (lf 3449251) (lf 6241361947) (lf 6241361947)) (lf 12416622761) (lf 52233044189211) (lf 811059)) (node (node (lf 55528894275619) (lf 12214255623) (lf 55528894275619) (lf 55528894275619)) (lf 9371806279240076607646) (lf 123710025195727) (lf 17249067233))) (node (node (node (lf 237585) (lf 3211569) (lf 237585) (lf 237585)) (node (lf 1053944579064422562) (lf 125356540198966) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127557309071496) (lf 1071984270166769830)) (node (node (lf 117108525670547) (lf 3440987) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834789) (lf 5839167571) (lf 139104127590605)) (node (node (lf 14832607389) (lf 3441023) (lf 14832607389) (lf 14832607389)) (lf 11584834534455803985946) (lf 68725987057755) (lf 2072795)) (node (node (lf 8412490009117514285188) (lf 16643981319) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17248526497) (lf 9371954918371161129118) (lf 3260675))) (node (node (node (lf 918828892453732484) (lf 3359035) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906250925) (lf 117661971955796) (lf 15906250925) (lf 15906250925)) (lf 7315529805) (lf 15638257833)) (node (node (lf 14429708439) (lf 3539301) (lf 14429708439) (lf 14429708439)) (lf 1499191) (lf 6241820741) (lf 16040943791)) (node (node (lf 12819095707) (lf 12080021509) (lf 12819095707) (lf 12819095707)) (lf 12685107357) (lf 123709890977949) (lf 14020102025498287898684)) (node (node (lf 100616656707747) (lf 14362001425) (lf 100616656707747) (lf 100616656707747)) (lf 13356277955) (lf 1013431976714698912) (lf 3195149)))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 1597573) (lf 1597573)) (node (lf 89464347826474012186542088) (lf 102265856147496) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8412670172895966150788) (lf 13134568226422340206660)) (node (node (lf 139273) (lf 3227975) (lf 139273) (lf 139273)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 6375989323) (lf 58830516477995)) (node (node (lf 50031738707987) (lf 3342703) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974313) (lf 14899929286) (lf 17248919761)) (node (node (lf 2886000675) (lf 16644087928) (lf 2886000675) (lf 2886000675)) (lf 11732696719070564040734) (lf 69825498701915) (lf 140203773386943))) (node (node (node (lf 1613957) (lf 3375401) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 123157382692916) (lf 58827831861283) (lf 58827831861283)) (lf 127008023109831) (lf 61029942616103)) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 136354877866086) (lf 3691421747) (lf 3691421747)) (lf 1712209) (lf 13429788191944845393964)) (node (node (lf 6241361941) (lf 3187075) (lf 6241361941) (lf 6241361941)) (lf 16711622825) (lf 50033349713947) (lf 8658034793)) (node (node (lf 55528894341157) (lf 14362001415) (lf 55528894341157) (lf 55528894341157)) (lf 17248542909) (lf 140202833862871) (lf 17249050849))) (node (node (node (lf 630813) (lf 3375413) (lf 630813) (lf 630813)) (node (lf 7315234859) (lf 138550679928886) (lf 7315234859) (lf 7315234859)) (lf 58829979607107) (lf 66527500755045)) (node (node (lf 14295670933) (lf 3277149) (lf 14295670933) (lf 14295670933)) (lf 33538661720085) (lf 6107619411) (lf 69826438324327)) (node (node (lf 6375612447) (lf 3178881) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 51133398294557) (lf 2089147)) (node (node (lf 1368103) (lf 17046683655) (lf 1368103) (lf 1368103)) (lf 1153025970829459616) (lf 6510338141) (lf 3416479))) (node (node (node (lf 253959) (lf 3506491) (lf 253959) (lf 253959)) (node (lf 8707709976289488486564) (lf 126458065109076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 100344827939109294114947140) (lf 16712016101)) (node (node (lf 7896026205551422750854) (lf 3457383) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437233557518980268054) (lf 121510330671253) (lf 17114718415)) (node (node (lf 14966841503) (lf 12483338298) (lf 14966841503) (lf 14966841503)) (lf 12685058221) (lf 123709890928845) (lf 16980484285)) (node (node (lf 127005875314855) (lf 15033171985) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 1153045214430625952) (lf 3326221))))) (node (node (node (node (node (lf 286725) (lf 3293455) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 15436226662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11953940561512599404548) (lf 7181492323)) (node (node (lf 9961593105864873607174) (lf 3162431) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243499) (lf 119861129461846) (lf 4228243499) (lf 4228243499)) (lf 14832771277) (lf 1908905)) (node (node (lf 10805747849) (lf 3359083) (lf 10805747849) (lf 10805747849)) (lf 104465954168982) (lf 120960574849172) (lf 9372022478413690945710)) (node (node (lf 123705863954589) (lf 14630469637) (lf 123705863954589) (lf 123705863954589)) (lf 9298010295745849426076) (lf 139103053717709) (lf 69826438225983))) (node (node (node (lf 1597587) (lf 3391779) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 125355600674856) (lf 128104984289447) (lf 128104984289447)) (lf 12027736546106338197510) (lf 130307766132933)) (node (node (lf 1319057) (lf 3342667) (lf 1319057) (lf 1319057)) (node (lf 1450033) (lf 126458870415456) (lf 1450033) (lf 1450033)) (lf 100949364644900102929465414) (lf 13355938164155175485482)) (node (node (lf 120407060603027) (lf 3473779) (lf 120407060603027) (lf 120407060603027)) (lf 16711622839) (lf 6510272597) (lf 1153052362330144976)) (node (node (lf 11208532131) (lf 139271) (lf 11208532131) (lf 11208532131)) (lf 12819292335) (lf 69825364451415) (lf 70927023808609))) (node (node (node (lf 1122439) (lf 3162411) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 138550545711156) (lf 102816082665643) (lf 102816082665643)) (lf 15638077637) (lf 13208337187768711561254)) (node (node (lf 46732801122323) (lf 3424599) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405347) (lf 139653681234026) (lf 3691405347) (lf 3691405347)) (lf 15101206735) (lf 15906726061)) (node (node (lf 12684861595) (lf 3441021) (lf 12684861595) (lf 12684861595)) (lf 34638710399003) (lf 12765570287405265141786) (lf 140754200363192)) (node (node (lf 99517413499043) (lf 15033491552) (lf 99517413499043) (lf 99517413499043)) (lf 17248542897) (lf 140202699612375) (lf 17249018081))) (node (node (node (lf 1679505) (lf 3359031) (lf 1679505) (lf 1679505)) (node (lf 7315234853) (lf 123157785346106) (lf 7315234853) (lf 7315234853)) (lf 981897982156300482) (lf 15638257893)) (node (node (lf 47832447049751) (lf 3309923) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608667668) (lf 102157552558725185994768402) (lf 69826438291535)) (node (node (lf 6375596055) (lf 1089543) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 68725987057693) (lf 2072701)) (node (node (lf 56628540153895) (lf 12080783412) (lf 56628540153895) (lf 56628540153895)) (lf 5033730115) (lf 106390194929471084095471648) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 3227925) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 16644186232) (lf 1384489) (lf 1384489)) (lf 15369543875) (lf 7181459491)) (node (node (lf 1302663) (lf 3547567) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 128657222615126) (lf 7449600047) (lf 7449600047)) (lf 15906611405) (lf 61030211084363)) (node (node (lf 101165137297544) (lf 3506539) (lf 101165137297544) (lf 101165137297544)) (lf 1515577) (lf 6376054807) (lf 16040960177)) (node (node (lf 1319069) (lf 15301640197) (lf 1319069) (lf 1319069)) (lf 69823216705591) (lf 9298167940976811344028) (lf 1720444884026638398))) (node (node (node (lf 73733) (lf 3178789) (lf 73733) (lf 73733)) (node (lf 8560081976655523119240) (lf 138549740404776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15503777987) (lf 129757943210180)) (node (node (lf 1812111379) (lf 3178833) (lf 1812111379) (lf 1812111379)) (node (lf 11879702697) (lf 139653010145376) (lf 11879702697) (lf 11879702697)) (lf 13893198023) (lf 59930565189709)) (node (node (lf 1286173) (lf 3375481) (lf 1286173) (lf 1286173)) (lf 12416622761) (lf 189122443133012) (lf 1153052362061512880)) (node (node (lf 1351717) (lf 11275395112) (lf 1351717) (lf 1351717)) (lf 17114325151) (lf 69825364418591) (lf 17249067261))) (node (node (node (lf 1122313) (lf 3309867) (lf 1122313) (lf 1122313)) (node (lf 837765199746654370) (lf 117659958689846) (lf 837765199746654370) (lf 837765199746654370)) (lf 1044949476048404616) (lf 131407143297191)) (node (node (lf 12147925139) (lf 3342681) (lf 12147925139) (lf 12147925139)) (lf 1482805) (lf 1712333) (lf 15906676909)) (node (node (lf 14832378013) (lf 3359103) (lf 14832378013) (lf 14832378013)) (lf 34638576050203) (lf 1810525) (lf 140754200363192)) (node (node (lf 125906229469349) (lf 15436144742) (lf 125906229469349) (lf 125906229469349)) (lf 17248526521) (lf 9371954918371161194702) (lf 3195139))) (node (node (node (lf 1417373) (lf 3522871) (lf 1417373) (lf 1417373)) (node (lf 11611234469) (lf 136351925076026) (lf 11611234469) (lf 11611234469)) (lf 5167996997) (lf 1908967)) (node (node (lf 12282159251) (lf 3424613) (lf 12282159251) (lf 12282159251)) (lf 101167217803412) (lf 51132995625029) (lf 16040943847)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 11658900734477227884572) (lf 123709890978005) (lf 1711438235534458972)) (node (node (lf 88859811084653856798556166) (lf 12483436602) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6644359235) (lf 141302345490593) (lf 3260681)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89462576903014139050622984) (lf 17046839422) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15369609413) (lf 57731139264549)) (node (node (lf 1695903) (lf 3342661) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 123159932829786) (lf 16040468655) (lf 16040468655)) (lf 6376005711) (lf 59930564976683)) (node (node (lf 32437673631771) (lf 3211631) (lf 32437673631771) (lf 32437673631771)) (lf 66524279119913) (lf 47834326425623) (lf 17248919785)) (node (node (lf 2617548835) (lf 15704342533) (lf 2617548835) (lf 2617548835)) (lf 69823216672799) (lf 1826911) (lf 17114718431))) (node (node (node (lf 1122437) (lf 3227943) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (lf 118211393151171) (lf 1062977070777794724)) (node (node (lf 3422773267) (lf 3277139) (lf 3422773267) (lf 3422773267)) (node (lf 11879686313) (lf 138553766936676) (lf 11879686313) (lf 11879686313)) (lf 16040714439) (lf 68726792429645)) (node (node (lf 2214830101) (lf 3473785) (lf 2214830101) (lf 2214830101)) (lf 136901614280873) (lf 51133398278219) (lf 679987)) (node (node (lf 29140078370853) (lf 12482723847) (lf 29140078370853) (lf 29140078370853)) (lf 12819341497) (lf 140202833862875) (lf 2105599))) (node (node (node (lf 368657) (lf 3260721) (lf 368657) (lf 368657)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 127558852591782)) (node (node (lf 117110136283283) (lf 3473755) (lf 117110136283283) (lf 117110136283283)) (lf 33538661834773) (lf 6107603027) (lf 139104127590573)) (node (node (lf 8117414157133615939732) (lf 3473791) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584825526706189451290) (lf 53332555816989) (lf 2072763)) (node (node (lf 8412526037914533249156) (lf 16644104312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17248428193) (lf 9371954918370892693662) (lf 3293443))) (node (node (node (lf 253969) (lf 3391803) (lf 253969) (lf 253969)) (node (lf 12684992677) (lf 119860995244116) (lf 12684992677) (lf 12684992677)) (lf 6241755205) (lf 16712016101)) (node (node (lf 14429905047) (lf 3359079) (lf 14429905047) (lf 14429905047)) (lf 34638307680295) (lf 6241820693) (lf 17114718439)) (node (node (lf 14966579355) (lf 12080685108) (lf 14966579355) (lf 14966579355)) (lf 16980091067) (lf 121510733455565) (lf 1711436585126035516)) (node (node (lf 127004935774371) (lf 14362484822) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 1153045214564941984) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 116559507521576) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1630279) (lf 13134568226422340206628)) (node (node (lf 270353) (lf 3342663) (lf 270353) (lf 270353)) (node (lf 12819226791) (lf 136354072559706) (lf 12819226791) (lf 12819226791)) (lf 7449731147) (lf 13355938164705535475786)) (node (node (lf 10404224882845128286226) (lf 3482023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416639157) (lf 14899929238) (lf 17248919729)) (node (node (lf 3422871587) (lf 16912449541) (lf 3422871587) (lf 3422871587)) (lf 12819325111) (lf 53332690034719) (lf 1153061708313116862))) (node (node (node (lf 73735) (lf 3408169) (lf 73735) (lf 73735)) (node (lf 10994520702001000833058) (lf 125356405981236) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486466157489704943750) (lf 61029808365607)) (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 138553901154406) (lf 3959857203) (lf 3959857203)) (lf 53331750412365) (lf 13429788191944442740780)) (node (node (lf 6241624093) (lf 3219847) (lf 6241624093) (lf 6241624093)) (lf 2039993) (lf 12765570287955625001034) (lf 70926621024313)) (node (node (lf 88255274378863047984037892) (lf 14362402902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819308721) (lf 123710025162911) (lf 2105597))) (node (node (node (lf 630829) (lf 3391797) (lf 630829) (lf 630829)) (node (lf 3288703013) (lf 139650191573046) (lf 3288703013) (lf 3288703013)) (lf 12175256455500821782594) (lf 57731273498665)) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782372) (lf 5839151171) (lf 61030076833871)) (node (node (lf 2080595991) (lf 3211649) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 68725718605901) (lf 1925339)) (node (node (lf 30239321546787) (lf 17046757502) (lf 30239321546787) (lf 30239321546787)) (lf 1153025970829394080) (lf 6510338129) (lf 3449251))) (node (node (node (lf 385031) (lf 3522875) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 128657088397396) (lf 1433647) (lf 1433647)) (lf 14027432139) (lf 136904835899561)) (node (node (lf 10805764245) (lf 3506535) (lf 10805764245) (lf 10805764245)) (lf 11437260579666835849238) (lf 14765695172) (lf 17114718383)) (node (node (lf 8191210140627843104918) (lf 14227767301) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685058205) (lf 139103322218709) (lf 16980353213)) (node (node (lf 100617059360931) (lf 15033573472) (lf 100617059360931) (lf 100617059360931)) (lf 55530505150531) (lf 6913040483) (lf 3162383))))) (node (node (node (node (node (lf 548869) (lf 3326223) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 15704342545) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11953940565910645915652) (lf 6913024067)) (node (node (lf 1302673) (lf 3277119) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 123159664394326) (lf 7449468971) (lf 7449468971)) (lf 15906513101) (lf 16712016041)) (node (node (lf 828750302433935496) (lf 3391851) (lf 828750302433935496) (lf 828750302433935496)) (lf 101167352037526) (lf 1761367) (lf 16040960233)) (node (node (lf 1319071) (lf 14630821978) (lf 1319071) (lf 1319071)) (lf 1564735) (lf 139103053717661) (lf 1720445434923434078))) (node (node (node (lf 1597603) (lf 3424547) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 126455112319016) (lf 128104447402121) (lf 128104447402121)) (lf 12027736550504384708614) (lf 130307766132901)) (node (node (lf 1450129) (lf 3457357) (lf 1450129) (lf 1450129)) (node (lf 26941189365801) (lf 128657893703776) (lf 26941189365801) (lf 26941189365801)) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 120409073885339) (lf 3506547) (lf 120409073885339) (lf 120409073885339)) (lf 12416639145) (lf 8120885333) (lf 1153052362330144944)) (node (node (lf 11476967587) (lf 1187847) (lf 11476967587) (lf 11476967587)) (lf 12819292319) (lf 69825364451407) (lf 70926889590881))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 139650057355316) (lf 102815948431523) (lf 102815948431523)) (lf 15637979273) (lf 13208364209916567142438)) (node (node (lf 46732801187861) (lf 3473751) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405331) (lf 138555109113976) (lf 3691405331) (lf 3691405331)) (lf 1712335) (lf 130307900350637)) (node (node (lf 14832345243) (lf 3473789) (lf 14832345243) (lf 14832345243)) (lf 33539064487979) (lf 14967087323) (lf 17181909176)) (node (node (lf 125906229436579) (lf 15301640199) (lf 125906229436579) (lf 125906229436579)) (lf 17248542881) (lf 122610245099679) (lf 2105569))) (node (node (node (lf 1286277) (lf 3408183) (lf 1286277) (lf 1286277)) (node (lf 7315365933) (lf 125356808634426) (lf 7315365933) (lf 7315365933)) (lf 1053955576194228418) (lf 15638257893)) (node (node (lf 10256632915856606773254) (lf 3342691) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 103915996881045) (lf 1744981) (lf 69826438291503)) (node (node (lf 6375858207) (lf 1106053) (lf 6375858207) (lf 6375858207)) (lf 68723570810925) (lf 68725718556749) (lf 70926889492573)) (node (node (lf 56628540137507) (lf 12214255633) (lf 56628540137507) (lf 56628540137507)) (lf 5570601027) (lf 123710025212113) (lf 3178761)))) (node (node (node (node (lf 286739) (lf 3277077) (lf 286739) (lf 286739)) (node (lf 31338833174565) (lf 16912449553) (lf 31338833174565) (lf 31338833174565)) (lf 117111747289283) (lf 106993846205060452603936802)) (node (node (lf 1433735) (lf 3178821) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 136353804124246) (lf 11879702699) (lf 11879702699)) (lf 8707854109071898132676) (lf 61030211084331)) (node (node (lf 101165808402568) (lf 3178861) (lf 101165808402568) (lf 101165808402568)) (lf 31339772813353) (lf 5839052823) (lf 17248936169)) (node (node (lf 15100813469) (lf 15301910628) (lf 15100813469) (lf 15100813469)) (lf 69823216705583) (lf 9298167940976811278492) (lf 17249067247))) (node (node (node (lf 172037) (lf 3227941) (lf 172037) (lf 172037)) (node (lf 8560118005452542083208) (lf 139649252048936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14430101703) (lf 129757943210148)) (node (node (lf 5570207763) (lf 3342673) (lf 5570207763) (lf 5570207763)) (node (lf 11879702697) (lf 126459138850916) (lf 11879702697) (lf 11879702697)) (lf 14966972619) (lf 59930565189677)) (node (node (lf 1946378261) (lf 3408249) (lf 1946378261) (lf 1946378261)) (lf 1515701) (lf 1794139) (lf 1153051262549885104)) (node (node (lf 29139809902627) (lf 12080021511) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309487) (lf 105784551419033653416149022) (lf 17249067257))) (node (node (node (lf 1188959098322862084) (lf 3522861) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1053937981860438178) (lf 119858981978166) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127556637982856) (lf 130857454854342)) (node (node (lf 14295408787) (lf 3359067) (lf 14295408787) (lf 14295408787)) (lf 33538930286643) (lf 15101206733) (lf 16980484301)) (node (node (lf 12684861589) (lf 3383707) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 53332555817045) (lf 2089213)) (node (node (lf 125906229502117) (lf 15704342535) (lf 125906229502117) (lf 125906229502117)) (lf 12685025441) (lf 8265145767599913156766) (lf 3219847))) (node (node (node (lf 1679517) (lf 3211577) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 138550948364346) (lf 11879686309) (lf 11879686309)) (lf 6241755211) (lf 15638257833)) (node (node (lf 14429642899) (lf 3457381) (lf 14429642899) (lf 14429642899)) (lf 103366241058964) (lf 51132995624981) (lf 17114718443)) (node (node (lf 14966595743) (lf 11274616837) (lf 14966595743) (lf 14966595743)) (lf 12685107381) (lf 123709890977997) (lf 1711438235534458940)) (node (node (lf 88859811120685952352403462) (lf 14227767313) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5570650179) (lf 123709890896033) (lf 3293449)))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582308) (lf 98967321215016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15369674949) (lf 59930162520101)) (node (node (lf 1695919) (lf 3162439) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 7449747535) (lf 61030076801099)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (lf 1405189058262908968) (lf 12617996332616565440534) (lf 15906709713)) (node (node (lf 2885984291) (lf 15704563818) (lf 2885984291) (lf 2885984291)) (lf 11732412989545260630046) (lf 53332690034775) (lf 17114718399))) (node (node (node (lf 1220741) (lf 3309863) (lf 1220741) (lf 1220741)) (node (lf 58827831877675) (lf 117659824472116) (lf 58827831877675) (lf 58827831877675)) (lf 127007486173379) (lf 1892455)) (node (node (lf 5570256915) (lf 3342675) (lf 5570256915) (lf 5570256915)) (node (lf 1450157) (lf 139653278580836) (lf 1450157) (lf 1450157)) (lf 16040845519) (lf 68726792429613)) (node (node (lf 4093911069) (lf 3506553) (lf 4093911069) (lf 4093911069)) (lf 16711622837) (lf 51133398278171) (lf 203416228479026)) (node (node (lf 55528357437477) (lf 14227767303) (lf 55528357437477) (lf 55528357437477)) (lf 12819341489) (lf 123710025195679) (lf 17249067233))) (node (node (node (lf 630801) (lf 3309873) (lf 630801) (lf 630801)) (node (lf 3020251173) (lf 128655075131446) (lf 3020251173) (lf 3020251173)) (lf 58829979623499) (lf 130857387475110)) (node (node (lf 12147990677) (lf 3490139) (lf 12147990677) (lf 12147990677)) (lf 29140480991253) (lf 5704933443) (lf 9298226494919463764140)) (node (node (lf 1302559) (lf 3506559) (lf 1302559) (lf 1302559)) (lf 11584834533905444192282) (lf 51133398294605) (lf 2089195)) (node (node (lf 8412526040113556504708) (lf 16912449543) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 855787295642878112) (lf 9371950412022486253726) (lf 3326211))) (node (node (node (lf 385041) (lf 3440955) (lf 385041) (lf 385041)) (node (lf 15906218149) (lf 123159530176596) (lf 15906218149) (lf 15906218149)) (lf 7315497029) (lf 1908965)) (node (node (lf 118209782145171) (lf 3408231) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579666835947558) (lf 5704818709) (lf 16040911055)) (node (node (lf 12819095703) (lf 12214255621) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 139103053766869) (lf 17249050845)) (node (node (lf 100617059377319) (lf 14630469649) (lf 100617059377319) (lf 100617059377319)) (lf 13624729795) (lf 9445746397716005126304) (lf 3260685)))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 117659019165736) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630687883331) (lf 13134550210374361710628)) (node (node (lf 401425) (lf 3162443) (lf 401425) (lf 401425)) (node (lf 16040452263) (lf 138553095848026) (lf 16040452263) (lf 16040452263)) (lf 6375989319) (lf 13355938164705535475754)) (node (node (lf 10404368998033204142098) (lf 3359091) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297269) (lf 14430027926) (lf 15906513073)) (node (node (lf 6644097059) (lf 16912523388) (lf 6644097059) (lf 6644097059)) (lf 12819325103) (lf 69825498701911) (lf 2105473))) (node (node (node (lf 188423) (lf 3424553) (lf 188423) (lf 188423)) (node (lf 10994736874783114616866) (lf 126455917625396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14027382981) (lf 61029808136231)) (node (node (lf 84672462880915) (lf 3490133) (lf 84672462880915) (lf 84672462880915)) (node (lf 3557187619) (lf 139653412798566) (lf 3557187619) (lf 3557187619)) (lf 1513254010252525584) (lf 15906726117)) (node (node (lf 85837127663781805736280084) (lf 3375485) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622825) (lf 12765570287955625000986) (lf 8658034745)) (node (node (lf 95119098552483) (lf 14630469639) (lf 95119098552483) (lf 95119098552483)) (lf 12819308705) (lf 140202833862863) (lf 17249050849))) (node (node (node (lf 9887797121271134814212) (lf 3424565) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094042157) (lf 116560715481146) (lf 4094042157) (lf 4094042157)) (lf 12175328513094859710530) (lf 66527500754985)) (node (node (lf 7822230220957683957892) (lf 3342687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782356) (lf 5839151123) (lf 61030076833839)) (node (node (lf 4228112411) (lf 3309953) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 68725718605853) (lf 1925307)) (node (node (lf 56627600613411) (lf 11274616849) (lf 56627600613411) (lf 56627600613411)) (lf 1153025970560958624) (lf 8657838175) (lf 3482023))) (node (node (node (lf 647175) (lf 3178813) (lf 647175) (lf 647175)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (lf 13758980293) (lf 15638241449)) (node (node (lf 10134659209) (lf 3539303) (lf 10134659209) (lf 10134659209)) (lf 11437260579116744491030) (lf 14765695124) (lf 131407411994831)) (node (node (lf 1318945) (lf 14228168788) (lf 1318945) (lf 1318945)) (lf 16980091061) (lf 123709890928797) (lf 1153060608667254972)) (node (node (lf 127005338427555) (lf 15301640209) (lf 127005338427555) (lf 127005338427555)) (lf 55531042021443) (lf 7181475939) (lf 3211535))))) (node (node (node (node (node (lf 155655) (lf 3178773) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 15704662122) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13758931139) (lf 6913024035)) (node (node (lf 1433745) (lf 3309887) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 14832738501) (lf 1925227)) (node (node (lf 87970997764232) (lf 3441003) (lf 87970997764232) (lf 87970997764232)) (lf 855785096552431766) (lf 5839151175) (lf 17248936173)) (node (node (lf 15100813471) (lf 15033171973) (lf 15100813471) (lf 15100813471)) (lf 34638576148527) (lf 9298167940976811344076) (lf 1720445434923434046))) (node (node (node (lf 873787397950718084) (lf 3457315) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 128654135607336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13893165251) (lf 128108474179749)) (node (node (lf 1712273) (lf 3490125) (lf 1712273) (lf 1712273)) (node (lf 1369121227842879504) (lf 136354475212896) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14966989007) (lf 1941613)) (node (node (lf 837756402579759250) (lf 3539315) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297257) (lf 8120967255) (lf 1071986469257216176)) (node (node (lf 11476983971) (lf 1187975) (lf 11476983971) (lf 11476983971)) (lf 17114325175) (lf 69825364451359) (lf 1729453183866994784))) (node (node (node (lf 1368199) (lf 3244331) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 102266795671606) (lf 129204227498147) (lf 129204227498147)) (lf 127557309087940) (lf 13208364209366475784230)) (node (node (lf 10182981046450943836164) (lf 3490135) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959840803) (lf 139654620758136) (lf 3959840803) (lf 3959840803)) (lf 15101206735) (lf 16980484325)) (node (node (lf 10805813397) (lf 3506557) (lf 10805813397) (lf 10805813397)) (lf 34638576115755) (lf 14967070875) (lf 16712007864)) (node (node (lf 99517413531813) (lf 15301927012) (lf 99517413531813) (lf 99517413531813)) (lf 12685090993) (lf 140202699579599) (lf 3162371))) (node (node (node (lf 1417349) (lf 3424567) (lf 1417349) (lf 1417349)) (node (lf 90673421238059478307651620) (lf 126456320278586) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1679437) (lf 128108608659625)) (node (node (lf 10256777031044682629126) (lf 3375461) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103366442524836) (lf 5704933445) (lf 13503516619794991923246)) (node (node (lf 10805829787) (lf 139269) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 68725718556701) (lf 70926889492541)) (node (node (lf 56628540203047) (lf 12215001142) (lf 56628540203047) (lf 56628540203047)) (lf 5033746499) (lf 141302345490653) (lf 3211529)))) (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (node (lf 57728185999399) (lf 16912621692) (lf 57728185999399) (lf 57728185999399)) (lf 125908377182403) (lf 1876069)) (node (node (lf 1695879) (lf 3195205) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 138552827412566) (lf 11879702695) (lf 11879702695)) (lf 1695823) (lf 59930565173323)) (node (node (lf 101165808386184) (lf 3309933) (lf 101165808386184) (lf 101165808386184)) (lf 66524279136309) (lf 52232641470535) (lf 16040927441)) (node (node (lf 1843361) (lf 15435874309) (lf 1843361) (lf 1843361)) (lf 69823216705567) (lf 9298154428528259072156) (lf 17249067231))) (node (node (node (lf 303109) (lf 3162407) (lf 303109) (lf 303109)) (node (lf 8560118009301034123400) (lf 100067638165556) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15503843527) (lf 127558718357668)) (node (node (lf 1812127763) (lf 3162451) (lf 1812127763) (lf 1812127763)) (node (lf 1450159) (lf 128658162139236) (lf 1450159) (lf 1450159)) (lf 16040714443) (lf 68726792478797)) (node (node (lf 4093878299) (lf 3424633) (lf 4093878299) (lf 4093878299)) (lf 16711622837) (lf 52233044189259) (lf 811091)) (node (node (lf 55528088969251) (lf 12080701492) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309471) (lf 123710025195735) (lf 17249067257))) (node (node (node (lf 1384585) (lf 3178801) (lf 1384585) (lf 1384585)) (node (lf 1053944579064430763) (lf 123157516910646) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127557309087880) (lf 130857454854310)) (node (node (lf 99516339626131) (lf 3391835) (lf 99516339626131) (lf 99516339626131)) (lf 31339638579237) (lf 1843409) (lf 16980484269)) (node (node (lf 14832345237) (lf 3408255) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 53332555817037) (lf 2072811)) (node (node (lf 6641602578041397330052) (lf 15704580202) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248526513) (lf 9371954918371161194654) (lf 3227907))) (node (node (node (lf 1679533) (lf 3277113) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 139650460008506) (lf 12685025453) (lf 12685025453)) (lf 7315497035) (lf 16712016103)) (node (node (lf 12282224791) (lf 3506533) (lf 12282224791) (lf 12282224791)) (lf 846777897163456660) (lf 46734814781461) (lf 16040943823)) (node (node (lf 10671579287) (lf 11275378728) (lf 10671579287) (lf 10671579287)) (lf 12685107373) (lf 139103322218715) (lf 1711438235534327868)) (node (node (lf 96218610196643) (lf 14228267092) (lf 96218610196643) (lf 96218610196643)) (lf 6644392003) (lf 1153045214564942032) (lf 3178765)))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (node (lf 89464347790445215167578120) (lf 100066832859176) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 125908377247941) (lf 59930430971941)) (node (node (lf 927837191354318982) (lf 3211591) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (lf 5302214727) (lf 61030076801067)) (node (node (lf 50031738740763) (lf 3309935) (lf 50031738740763) (lf 50031738740763)) (lf 12416639157) (lf 122609976533143) (lf 15906709681)) (node (node (lf 6644080675) (lf 16643981317) (lf 6644080675) (lf 6644080675)) (lf 11732696719070832476190) (lf 53332690034767) (lf 17114587327))) (node (node (node (lf 1351813) (lf 3326247) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 119858847760436) (lf 58827831894059) (lf 58827831894059)) (lf 127008023044291) (lf 61029942616163)) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 1450153) (lf 128658296356966) (lf 1450153) (lf 1450153)) (lf 8781650092566125297862) (lf 13429720636300764741676)) (node (node (lf 4093878293) (lf 3539321) (lf 4093878293) (lf 4093878293)) (lf 1515689) (lf 52232909905995) (lf 2039929)) (node (node (lf 55528894308389) (lf 14228185172) (lf 55528894308389) (lf 55528894308389)) (lf 12819341473) (lf 123710025162959) (lf 17249050873))) (node (node (node (lf 368669) (lf 3326257) (lf 368669) (lf 368669)) (node (lf 4094009387) (lf 136351656640566) (lf 4094009387) (lf 4094009387)) (lf 58829979639883) (lf 1908841)) (node (node (lf 14295474325) (lf 3539291) (lf 14295474325) (lf 14295474325)) (lf 33538930286629) (lf 5704933395) (lf 1957999)) (node (node (lf 4228128799) (lf 3539327) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 68725718605909) (lf 2089179)) (node (node (lf 8412526040113757855876) (lf 16912539772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1153025970829459632) (lf 1843297) (lf 3350935))) (node (node (node (lf 647185) (lf 3473723) (lf 647185) (lf 647185)) (node (lf 15906349229) (lf 125358553464916) (lf 15906349229) (lf 15906349229)) (lf 7315628109) (lf 15638241449)) (node (node (lf 118209782210711) (lf 3424615) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579666835947542) (lf 12544200348022960848916) (lf 16040911023)) (node (node (lf 14966579351) (lf 12214902838) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 121510733455517) (lf 16980484317)) (node (node (lf 127005338443943) (lf 14630920282) (lf 127005338443943) (lf 127005338443943)) (lf 111063963566275) (lf 1153045214564843680) (lf 3293453)))) (node (node (node (node (lf 1597575) (lf 3211553) (lf 1597575) (lf 1597575)) (node (lf 101716168335525) (lf 119858042454056) (lf 101716168335525) (lf 101716168335525)) (lf 56630687948871) (lf 13134568224772871192612)) (node (node (lf 663569) (lf 3195211) (lf 663569) (lf 663569)) (node (lf 16040583343) (lf 139652607492186) (lf 16040583343) (lf 16040583343)) (lf 7449731143) (lf 13355938164705535279146)) (node (node (lf 120407194837147) (lf 3391859) (lf 120407194837147) (lf 120407194837147)) (lf 12416639145) (lf 122060220711062) (lf 17248886961)) (node (node (lf 6644129827) (lf 17046683653) (lf 6644129827) (lf 6644129827)) (lf 12819325087) (lf 69825498701903) (lf 70927023841401))) (node (node (node (lf 319495) (lf 3457321) (lf 319495) (lf 319495)) (node (lf 10994736881380318609451) (lf 128654940913716) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15637995717) (lf 13208364209916567371846)) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 136355146301546) (lf 3557187603) (lf 3557187603)) (lf 14027448525) (lf 16980484331)) (node (node (lf 10805813403) (lf 3391869) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 12765570287955624935450) (lf 1693423836756508728)) (node (node (lf 99517145063587) (lf 14630838362) (lf 99517145063587) (lf 99517145063587)) (lf 17248542905) (lf 140202833862815) (lf 17249018081))) (node (node (node (lf 1286289) (lf 3473717) (lf 1286289) (lf 1286289)) (node (lf 7315267629) (lf 117660227125306) (lf 7315267629) (lf 7315267629)) (lf 120410282221763) (lf 66527500738601)) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (lf 11363446580124630417428) (lf 6107586627) (lf 69826438324303)) (node (node (lf 6375596059) (lf 3342721) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 68725987057749) (lf 1794235)) (node (node (lf 30239724216359) (lf 11275477032) (lf 30239724216359) (lf 30239724216359)) (lf 1153024871049330848) (lf 70925010329681) (lf 3514795))) (node (node (node (lf 385055) (lf 3277117) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (lf 14832738507) (lf 2040041)) (node (node (lf 12416376981) (lf 3228009) (lf 12416376981) (lf 12416376981)) (lf 105015642742935) (lf 14295793812) (lf 131407411994799)) (node (node (lf 1297054836638056464) (lf 14362001413) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 16980091053) (lf 139103322218701) (lf 2089087)) (node (node (lf 127005875298467) (lf 15302008932) (lf 127005875298467) (lf 127005875298467)) (lf 55531042086981) (lf 6778806339) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p2457890 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x314e49888f6989b27bc62285e7063a16bc4fb84d3189a278c62889e7061e0ae46298c550cd61a0c33a8a0313be27fc2fd81b718af1cd448e87e310b2239c16f84f50c39315605380a501420224043844f0e5a1cac21886bf0e05314e05380a10cae113c218851714062fb432e89de98a3028c0508c4f81e60c840864c4b814602841858c4a989b179c62280a501460df419683de989703cc0864c45863a018c02f85910b5e163a33cc72b0e5a1bcc3638a030cb227fa18ec9ef13e63114050831d0146043418e80a30142017c4b58c4b0bce0cd408380dd00461d0405380a10112269c031896b0cf21064337843b0891312e4f78c4913e50c764f989ef063a312629189fa863b27bc4f98c4513de179c18e80a30142017c4b58c4901d60ca406e810e9893028c0508085134e03e405b833b021d311e3ac89ea863b028c050831d188e282c19a810e988f14944f9431d93e602144d380b701f20c74622c5251415310e36b863e98831c0c3944c3f9612186a61ec1ff0ca930ee0ff86529873029405086570cbe08c44ef4c378db218fa61ac59d0f0930ce3b98add95ba23aa618c6d90c8130be26d87c6985b11642a14c2b8f721df2614c6a90ed9309e0f18642984b135426b8af098472bb417b4af786b20b9a3e5c93b0f951f363e683fd15ed2bd657a808298430ae417b4c1f8d461a74237845a98370294051830f18351fbe3f7805c8f930e841ed47c78f921f1a60ec38506b20f6a60dc9e7074e0f7260cc0a501461dac3b9879f06b20d7c50983db074227aa60bc0830dce200c46d8916982b08d411c853d0a76045408c845908aa2bc2609c66b162a193244ec939113930461f9847d0831303e3b7893d0fc6252c5724b9d899a2e725a7c381169d303624284810c55302e37b81fd0c9d302618f8300980f06342c085f297ab10e45ea4c05891601c42c086d4980710dc600864d0a421bdc37a80f7012d300601284370c9a194c37b820297ff121c20c4bfd8dee1caa5fdc0a3014e17dc4fd4bf980c2018c05386d50e592fde15c82bb148e1d6452d4bf58e9a1d445638bf38b322a6a481c16902ea0f6a29bc773127a1f8c481891d0d3614dc39a4bf18df22fbe262872a97db0cdc5f5c18f02192fa61be82e897cf10bc3264b158dee2c525f2c66b0c9d2f8e499873e97c3063c5aa47e190c21f8439f4bdf856e0f5a5eec4cf0bdd2f6e0f7822c97b316dc5ebc42d0a3d2f5637a864c97a710542814bd187162e3a5e7c9930d52262a5e6c1d90c9d2f2e20a84fe97930c2c3a24bc786161d2a5e2c76b17872d1449e4bc1929a239a461c931118522fe4a688be916f22dc3c24bbf931e2cfc4c5488581060e544008915110912560e586770c59124e2498494977b0cac5b54bbb86562d523f0c7e1126d2ee61b682e691bb0cac15b83d4900b23743ebc0830fae20125dbc35f069d2ed626c85950a792ece371878497630ae416f4baf8b261e225d6c6c900e121063f08840907b24c441e4bab968a239a5d4cb990edd2e9e473861c967f00c40178b3e974b1b1c5d1c4150c552e8636686cf028e01c25cfc6cd0e592e76364872c96f71b345bd4b9b874e2d6a5cccadd10b92e5e2fd863e972b17ec3214b9387360c0a5c8c1f90c9d2e3e2ce8788971b2df441d4b8b886219325c4c29b012d22de45b894a970f19cc3a04b858cd21d025c1c5a50dbe1e2a18ec31d0e89125624a878490fb21f41b5432f865e1d125c0c94110b52dfe2d7851a96fb25044744b7b8d9e01c25bcc67f0e812dde36c864696eb104427d4b738fb624ba40ac93910292d363428b4c96e31e24250878696df020c08e87fd102f24ec40b4b6d968e1e225b5c2b707b920fe20b80708fbb1f7441f4b698e6a21644a6891c881b103427d4b678da601c23a1c3390e852d963b78b63925a2d864a0893e96bf1f6447a4b5d8f4616643c44b5b862e0c0a5acc4cf0bed2d5e2dc851a967b2cf441f4b55856e0f7a5a9c6d70c9d2d463f08860969f0dfc03848bd925a250442d82de8fbf1f7c45e48b9928222e25a6c3330e8d2d2e476885e969315ec27d4b4792562d164a6894a96872c6c4954b418aa21dba59fc5fb0c392cf648d8932906724a44194b3b869a21c63f1887096730aec59bc02f005a0b7a59ac3230e892cce218851c9663106c28e4b2f8cea2cb620a845096570cbc3e08742965316ec2fb489992522262593c6030e692c1e583885a964b19a4591c7bf0e81212648a884896430aec1af82da963f1e7c39f4b1d85720c340f182df0c86216458dc94d11e52c662fd861a962f18bc31684890d9601c2586c4b316192c5637a809696271e7c3c34b118bfa1aa434d4b0f929a240a586c29f012d2c2e2fe86a2961323a4583c94112592c1617a8641160721a447cc91b11f12c060f281e715c32b840094aff835618c257ec0bf05bd23b63ee88ec95f7078c17a4af98a322b2a57bc7cb002522de3f188b695eb1ff4579c05d0f9a1fc23e3c7c700252bc6009805d0f8e24e43f74aef85ea2bb64958aeb929a218a573cae70ff52ba644e8ae7927222aa572c38b0f0d2b8e218851895c3020c3e5893b0ff92b7e3fe808295bb1f6c4a14adb81e6147256cc1f90ca52b5e06c84fe95ab2b2c569c41509f52b46543852715412b2e5658acf959a29c42938a74959b14a42928a84959729f45468523154d) (ReplayFast.packedGroup 6 0x332e3e28aca84470c7c1118a7d19931f043a4c6850e91088e18f830103e207d45c989b713de25f439b80f3159603ac0278ca7031e009c0878097084e130c227822307aa331e1b6837101b9331626c8a7299871f14267872a99831e743cf8a7f056e0dcc1eb4cbf975a1cb265ec0711977104c3154bad8d962eb265cc30f0736292244ac939112932de0fc8300996b0b041c5834e996705d40bc851a99630e4c2d58788853324c44a88786849b0d5c3ae8299049932be58382da995b16142c18070995715fc2c080709953196439f8b430c85329e1d280ef060532963ab875f14dd328e3ac8a60994300e43174c9d923e1cd264dc1e3160b180c5824b89808e2e2264cc2ad0df61caa637c035007213fa624c2bb0572291a503c1b7140e31125fdc5fb0bfa2ada3fdc9390ff5281e5a582da88cb0fcc2324813806a00e428040638ee21dd403189fb0ad614944f7406380c6282c293877081cb020c0728801122a204a47bc2bb05b5018e3ba80630aea27bc3b8856f1891018e3b88c8d00c6141433f88f694071aa43b548eb8d4e1daa031c31d00c522ee49888ba8fb324c447547718ee21d443ba47718eea0c7450787710f3a2fec3d08c988ee331bc4f38a0f0ee2282c3ba854b0fb2278c3ad875f140e27ac64c835f181e1b645018c8d8f822e123eccc8d0ee21f64505432f8f820cba646c31d0ee2282c031c0a70146017c0318c8d0b2131be4f9877118de282a64cc7571425320633987468ee327cc64c8771063a31ce079851a8ee331cc5098a0f063a029c051805f00c6152c64d8c81193a280c6518b1f0ee23282651c79f014e0294051892d125e2504498893f12a21dac3b786a706b21ca436b8b13070a0f6a640cc9b13ce0c7405380a300be018c6408ca18bee164264dc31d15c6326a64ec31d15c5326e4f38c7314261dd464d838b1939327e30186d918c5326e5018c9b13cd32763af89ea993731cc5098a0f0f3e1dd402f80630f8a164464087710e7e24bc498895116261b643ad8a06993332643ba486b911621aa64cc56f0aea27ec64bc52913dd32463d885f698eb18fc20d85188ee319643b889fe98e71d5c3ba4c6b863e0f7a3bbc33707a91dd618e80a70146017c03187750b1231ac2c74775863a1dd43bb8ae313e51dde3bb8a0b192215ec63a48f7814e02844d38089089e1144204843a8eeb1dd447b4c41968e1e123bac775192123de3bb8a0b140631cc4ff85fb0cb232442bd89fb13ee0c743db87a30b3231043c28951126223dc31f841b0a4e14644f94c41814e029436b86d90e521afc503477799221ddc3dbc74d14251dde3db8c910efe1d3c3bb80a7014a021c0448b8518811ede3db8c90992b31543c24c9383e6193a648c31d00be018c2c680a701461f142fb4b6396c61cfa3b8c6570ee1312e6408c4b13cd31fe1968c7e991f0ee41734c7f8146028463f4c8d8f7e17da645c385060131ce639806300be163c33a877098e70c7405380a300be018c3638c6b0b1231b633a8ba298d71ee42fb4c618cea1cb2623c5fd0c351ffe3ff8082965b198c3154679814e029432b867892971b5c39448df91c2237a3edc0bf09fd1f6605180a1066a31fa2e1c6a70c590ce61af876e863b252c2e189f3063a179c3d689fb0a4e282a18ec31d18c2252c2e189f30a960ce23b8c0a701422cb22d9c6810e810ce650780a7014a028c63689e706720cb41ee83df0f320d6439587290d4e1dc449f87d9125a31ac32b873f06221a0c4ef433998da279c50780a7014a028c030805f13c6311c3cc83a10e5227ac1c186a706be0f7c3b989430b661f6c50588eb067231cc4ef4c47814a028c030805f07b61d641c147e3940e1bb439445b3927a1f8c62389f70b6631d629389fa98db029405183a718330c841ee431d98c2283c4a585c313e60c742a5879d18a2282c3d289fb0ad627dc6368c190fc6311c19089e6988f136463a8c469833029c052893d065a278c60c86a70e5a1ca43768a070d5231ee33a89fe988f247439a82c1188d31d663a86f30dda280c3018a0698eb029c052872b0cd619d450185fb13fd31b605280a30f2e0f72630c5c3063a022404285750af61732628c79d16f1252e2e1831d011202142e9856b0ba9170e2e18a1318da283c4a5879d0f3e31824a5cc7518f6252c3a28a0a929731d462889e70b8631b45078a13063a164c2a58c81129531ee63a85c318da283c50985930a960c2c19d8a0b1297029c0528c7b0cae1cfc495892d0fc61f644a5893f0f0a1dac644c6d70d4e1ca263dc0a7014a31ea643c5fb184d31d62e18089010a31d2642c0a70142195c32f8451082a27fa641c38506b20f52640c0a301420c2c18789e318ff03640874c7d97861dba63dc72d0e561a9c36b8c798ed631de5e1878498eb179c2a285d098e7029c05287410cae19a4394867314061a9c62289fe98e3210410e4c6f814602840798329021931b618e8089010a15d42bd85d09663037c5984c438836310a634c0bf1899170e02f80630b72170c3a6858c989b0fe427f4c45836e2c625e0cbc110c50c76031805f063a31142dc85c30b11311662289ef189a31a44fd4c6b8cfe282a634c5291416319e3db8b7898cb1a9c30c4c6383c61902626c5e7189a31865bc8a0a98bf0ae45afc1e30e6a19045af891e98bb0bd462dc95118b324c44334c5592a2)) (q (ReplayFast.packedGroup 6 0x99a0d0c8270341200e41181a0900320940d047f99052068209ec81d0279020e40180828feb2004041405d8ff201723f9c7f300b91f563fa805c80271f5400947d38fa6004a3e8c7d100251f3e3e7801297f310543174bef803e300a5bbc01f18012c0601f8b0095ab1cdc56a4b278bf632a258ac0a517f12c363018b76927f0c8465347ab8cb6311233cc7ab0cf112f63de8c06884b0c2c60d40e7807a039a153c09d054d05fe04d817e818f00b406341bb805e06ea0f5c03f03d507a601f81e883db00fc0f6442180821082211c041084910160208422880700c4201440180621002026c031080900ae015804c813f027c25e492f84d6334a48fc03917fd10ee024843a81bb00d406e486180922c32101c047040503e602280f883af00dc0eb4207808e081a104c047041108160238204883300e420c41d5806e07520e8c03703a1074e01b81d2839f00dc0e7446588fa119214cc0391821048609089b713de0e741cf809710c20a6415b8b150cda2fba42dc18f0bf11d264a0891f164d0a6614c886102420e8454085b319ea29f214cca7910c21d2453a85b314fa0cdc65c89b713de04841ce839f012e131c15b83a115020e1442d893f197a1cfc14c892e997b27bc4be86570cb2219c5d68a769973048465c8a3306da063c5dd493f93de25f436b86d90e5233cc53d485b86e206341ef4749866e04844db89ef073a0e7c04b874910b524260c583de90b7175c42d474990c21d22474c4b5094e1caa433c72509521cb2430c1210f8226dc4f7839d073e025c3e2885b8d061314565842d0e87013c227412182421e7442d86570e8629f43ac8cf51501048615b8120849b246c4844121866e04844be824d127d048612681210b6626dc4f7886090c710c4290424d824209341e583cf0f8226dc4f787c510c3218c565424d8f821f1419b89ef136e04844338b15056e0f540b488e91595088e027810e8243216c32b89ef12fa29e4090822306e20dbc038824d14fa196415b84cb197e29da126c6570e85088e09082b719d904861118a4914f2219c67e885b0cae27bc4be87c114fa19643d987bb0f8a1c1c53b8a8114fe29d466a812106b20db41b8836f146601c415c84130c6606ac16d8861111625244ab876f0bb21e12090ca7910b61f0453e865914ee219c3838657136e27bc4be862b0c5a102c20981c90382009c03881210499219e65e8cfd10b6195c1118a4913de25f43af875914e62a043a18a7d19fe0db41b8836f146601c415c830f19f62e2c3278a7103b2168c3c289511262219c17c80df199d33ee15b8cfa99ff0adc6768cbd856e32f266ac30b061e335265ec7c114fa216c32b89ef12fa32f41b8836f00e233fc67d485d9262217267fc7c509961c9c24487fd159533ee32b89ef12fa29e432c84cb14ee2eb43934cbd8f82216c32b8cbd0f8a33ea65ec7c114fa0cdc42d8a790cb229dc32b89ef12fa32f41ea49059282241267ec2b719fa1b5c42d865713de25f467f837106de33840384cff99fa33b619b83d68ffb10c422347f199e21b7c04187fd12761fc467686b10d5e017267ec7b315021f143e086d710b6195c3ae8a7b0db229e467dc64d08622b2a67ac79f19e933e626c8a7099ef13342fa4cf58ea629fa679c6c10d8601c23fdc7fb010533c62b18cef86ce1dba676c76d0ed60d9c1b2856100b933ae145828905e933a61c98ce78b421e22672c13905b91fde02e88db0fed338e2a88a7299c31c94242872a99ab3354519485b866e216a66fc18d07b5336e2fd8a768f971f2c009489192522242609c27f04fa0bd25f5c0bf05b9223e49d888e90b70adc42d493f809e304c5f5485b927e1d2442d850507ba063c5654c13831e043c60983d899a706940ea4ccb809e0412663c04f021933062a8876a982702dc663493f90b614143e08cca90b70adc538885b14f226dc4f7886291d310c41ea8c1302da1482431c6710862013c117844f03ee147428c80f1094e025a42dc2231492218c474867d19aa1d1c5198a7d05720c3c66987591502330439f892d128224fc42d8cdb17bd33760f286070c81336e4f7897d06b20dcc1b8836f05b629fc03881ab08261db4353863299a719f466a8a330446292415c874714fa0c3c3ce873f125a250442d8cd299b313242f84cd3809e042c08680bf07a60b7c0d5823095fb1b643c24ae7897a2b9c04148f38b261e12474ca7710c625f40278cd3009e04340c2810b028e088c5248635136e1e741e983d1199229f43d986830f762a04117823114fe07640d1820903560a54474830f1466032c1ab875f025123a62fd8b1f195224b420d8941089a23a41fc861c90c7088c52480df11e619f466a8a3305721d64540874714fa2bf41878cc10e7e24b44958941129a216c43182f903b20adc1eb822906b2335e0d582da95fb088c52480df0f3a3354519867d009e1d1c53e830f0e7e0ae4496892b1282253442d886305f20764117822d07a606ac57e810e99ab072c5dc48f391e625f40278cd3856e1a0c1eb8231045e0db41b781a303a933462c9851891e729dc3ac8a81044617ec31a8a71136e25f402780ed056e1a0c118822f035607640d18027041210a414a829d089a113c1fc8c110e32187435288e714f6253436c88f30c8132f615b804f031608c45d681c919792fae0278bea999f2b2c666c04f17d9) (q (ReplayFast.packedGroup 6 0x2af432e873f125a2e0415d8a131342105427f8623017e32b416f86d315fd352e36c8c4198821cfa6a4cb8716722e945218a2b158a0c4c6a28abb0cba1cfc4958b450f0a1b645608d478d7a31b26a2c6631a75350e3c2895118a62dcc31f873f08362b6c65c4d41882a2ccc21884ff01fa11325d2c675174934fe20a84fb195a1b4c3154d3d88362b6a69dcae316662e2c25a81770ba134e613a81ce9a6f0c8469ac0f3060534ce1ad81b305b534c610e821b032607b2697c4e109be045c5704c45913a1fba311c4fd09f602fc31182dd06b21df259ccc4516722e1c5654d2d94921b1c392864f0c5a0ad40ff81ce9a5721d44688c1506992ce66228b87167134a652c8c5b935e0e2c18681e318b5349e62c8ca098b7316c6504d258ce618b2691c38b15f5348608e80c71016206268fc38b05ed347630186d9116a346e4a787849a331b5c3914d0b8e9e2ada59ccc451a16259459c8d13958e2aac2938a90967332a459c8a8d143a0c4c689895116e63472689c7850e9e2a2c36c8d1915112ce66898ca91a462ce44a88b731a36347c5534d1b8a4e282c4cc8d0d0c062ae420a86650c5e18ac3688275134e32b406b8502967334844598b811a362ce42938a9296730c4c59c8789071a0e3c3c2872f0a4e27044fc874f154a182430586950dbe150c3ff81190f9d348e6918d139a262882691c2bb1a4222d426c8a930a4e2a6a690c92d129e346c68fc3131a3b1cfc32b8ba49a371e1468686d9157234663638d118cc62e8a622cc4515a22de45584c4596f23114685caa9158a149c5474c459952342c5468a91143a25fc4f889b9146a0c4c32f8c45036e0aec496892b16fa2e045a2874f05b61e243c28a8b06ba0d6c1c7838d0bfa1b7c687c61b15be1aac5794d0b92ca32a415d8d0b1a1e344454f8983137a27d450f8a9b036e0c4c32f8c45125a24ac3a78b7d17022d1454c861b05b6345e3c487850dbe1aac356835d1a2b0e3c1c68af49a230aec26c88a5125634445638c45145934466888d138a4e28a2688c2bb09b222d44a78789070a1e14452892b067e311460189990dae343436c8ab906420c0c1808bff01d607fc2158048988b0c4c6224d0f9a1617f42938d0d8e9e2afa685c2bb14422a4c55384d9062631143a7892d154a17f445a474b8cfe1d2a684c11915e1341e3a78a269a0b202c3f94d038e9e2b0a4fbc38b0e9e2952466c9f7003e006c00e88cc9a0321ac17a4cff857622d267ec88b161e305434e4cbf997e046a67dc607080903961c680e499eb20443ff4ced935e335645a894e99a717ec45a4ccf903e05fa65ec5ff197932fe40b8ade997b18045704cb999720c441898a2e997328541878a16995332a465c8a930b462a1265cc5990b3a2a0a654caab1522165454f4bf597ea2a9a650c2c105e9327655385511535321e25384b1089d311639f8ad10cbe28842938a1c986b036c1bd82e8986329543548a5098372aac2a88a9e98232ad432f8a2c980f2eb403884170c6107f60fe86549807295c53589af158d30065588c29157d2ffe335864c940f01a4032858d1025276e02480450a39275e258843a93a7180c61849cf954a154454c49c7938e272e56186a91569271e56189bb1569270e5fd89bf8d5218624ddc5fd0c3126de01b8ca0935f0e2c3c445cf956a28b455e8c8714b5172e2e780930b9526ae2088448934f2664505807092df2a842a88a94925324a44b7876a932b13fc0a784fa930303d4181496f8eda0d7c51c8551146d25ae48a8527004d259651c8a350a4e29024a6c049008e1952289c51305f124be0d2892e928306dc590493b8652294249cc2eb05d209cc0e8492992521daa498c66f0e8d24be13581ce9253298c2a88a60924f06d458c49258cb6281a491c7a11869009e4c08026923b25f448e491b933a246a48ac989122923fe4cc88fe91cb268447248e3932a238a470c97311c1236e4c888da91ab263446a48cf92de233a466c9851199025e4b58096911325ac44440438066010a490c037125d00ae04c803b0055025e4b28096803f007c04b401d803a025a00dc01b012d009e4dd8026923b26dc013491b93ae009a48ac9c3004d23fe4e9802691cb276c01348e3939e009a470c9af004d236e4e5802691ab271c01348cf9356009a466c9bf004d22264d38026811b0234013408b8116009a024c049004d011e02380268087010c013408f811e009a022c045004d0176444805c8027222400948579112215a41bc889106d020e46d80828fa7236c3e948a191b622823f6c8db0fd91fd648a87f48fab24543ea47d1922a1f42429c91510a51fae48a87ea904724a441147cf92521f3a463c92911fd20b6494882c902324a4408480b9252202a3f4c9290fd1227e49d889e908b24ec422480992762022413c939104d220e49c8882908724e4421482f927220ba453c931114d20064988800916b250464e48039282200a459c941119d21ce4a08872914b2534452488b929a2332133c88b04cd1fe644587f890f7222c43d44a391c2128a40ec8e1103922c647088d4915f23844634479923611e20d0c91b03411cd649387349153249439a48a792421cd2452c91d0e69213649187348c1b2394306482991c61832271c8b309c5209e45784e2904b22d427148239162138a251c8a9094511e64528478903b229c23c4267909a) (ReplayFast.packedGroup 6 0x2902152c8ab013d099e3118b39054a29d45558aa914422a4c5bc8aa7062635dc550826710b22d445a289370e7e195c32e8aa3171635e436b88f284cf29d45108a931aee2a8418984d313f2261c4e08aab057635bc13385930b4a169c45b82df03561d3c5528d790e7e24b449988b91a7e13dc55183f91af7199431748b79526164c53a8a211aee2a8418984d313f2261c4e082bb018635ec4a88d790e7e24b445a8d430b4e16946a488b69af335e45104d7b94422dcc39f8d798cae1974551843117161b1c37b86530a3e18b40d180f3040522de30587cb1af22b7a133ca75152628846bb8aa11ade0c4c2698aab0576099c16f81ab0e9e2a9468e8aa30cc618bc5c583f90dae22dc27b426794ea2a4c5108d77154235bc55582670f1226bc1c28d37149d099e53a80c3018a2a4c26989f9130e270415d8951129e229c459853d0a76045c1338d429adf288415d8d6e9af30e3437087869adf152c18984f31add35de18984d30576197c39f892d116a17ec2fe8aa3154a35d6218866b1ae71bac3264d71970e2a826b7c2dd06b23576363877c854b188c1528a8116f214a45634d0d970e2ad2152c623167235741528d0d0b3235b62948a729ad70c4c699c2bb1a6534362948d0c9a5b0b7c277c72f09de1872686cd5d062629fc248892b168a26bc3c28d2d1a1a29da696c6d70e9e29ec36c8a790cc634b2686c9b513da25ec32f893b1ac9124639f86570cbe197453b8a7908622e2c36386f70ca618b40d18adb04050a961528a7f153a2b142cc8491135e34a2248c5990a9a134c4cd89d5057625444a78955114e22cc46f853b0a7a045408c81170922300e5c38ab2854b0a94601859916f22a6a612c1ad03663092601c789070a0cfc5bc8d3718050a964a788b312a20aec5bc8a7d132e27445048a9b09a615342cc88a70a7a14ec08a8119022e3434133c3ef129e22cc4ab8c150c16115422b868f0f961f1c3f78adf06b606cc152826689230fbc2fe86010f96004c40f88a302fe178c234849108b935a65c38a949acf135426b87c69acb1d3c53d4d5d94362de4685c5291451209e07981088c472ce43118827155228845508a39036e0aec6858aa70626197c39f892d0e9e2a942fe8c4c9a171d143a08d0b1a871d3c5524d0b8cae0c2c15d8a21036e2aac2fe8c4d10ca253c1918a4f135e0e2c17b8c2d8b26267e06f851a904f188c59c899f104e28ec5218a37185a1d3c51f4c2d8b3228542fe8b791482197c616873f197203cc28e8b33083628f436c8c95186d30b62fe89e1135a25c4496892b168a1e244d78785070a0e3c1c68a2f0dbe1ffc61682c7035e08e440181d906420c02616c8b31a161ccc1648349185a1f3a685cd49116a341e27087ce98b70c8c517838b1942078c5c28a3c904f267c3118b39104e341c62d8d5d1a8606dc18982bb0cbe1cfc4968b8105b624ac5a287890686342c6b08a9c9ac706dc2fd87ab1766187456f847515e535865c082df017e22cc27e8c4d0a961cbc29e4d0b836e0c4c32f8b8105be02fc45984fd189a152c397853d1a15357e35c805d1221316e62d8d5d956635463a78aae98b7350c62d86570cb61d046a84d438b322a74685c74f1531316e4fb8c5b158a2e1455d4c5b9a1a2e1468549f798b627dc5628d29966a29624fbcd0d0bf606dc15d8745061631344a78789064627da683c8271a0e28aa413c99f0c462ce44138a23143e34a432b87411452196469d8a249a5316646948a290e8a350c5c28a249a870c2c2fe82bb0db21e144a88c5918a618fc20d851d01be347c1948a169a5316642fe8d29144a35646a14d5b8472200a6acc0f31665350e65c8a170e7e2d1c4d74d298b321b646a14827933e188c4138b389a2f345c32b865f0e822b1268bc99b141a275449d8ac5170a1d1455d83231a5124ee0db85fd06261cfc496892b16fa2e045a2861b1a2e23da413c2bb104e24ec2c98599152a2a6c2fe81b70e8214643a2865708360c2c62688f5186e2e1454b493b904e24ec32b87411562196c6a8493b904e24ec4a787850db22de46a8cd511571355e50089c915e924ee413893b1aae0c2c186874514ae03cc639851d096224fc2e84d57836e17f415d8c4c9aa72cd4526493b95621d1449d8b85155924ee62d893a904f0aec27285050626354c2cc8a95130627d42fe81b70cbe1cfc4968b7d170222d430d861d05b60b7c05686ab0d5a0f941ae88270fdd354e6a986570cbe197469d8aac9aa70c4c15d873f125a24ac5a287850db2354c2fe8d55836e31326a9caad1aa319ac69d4d4f8a9614fa4cfc623133d31d639f8c4d1259267e5228ac9133e31a65bc8ac6989b2df45c0861d18d20b7a4cfc2bb156a28b40db8c1106261cfc4968b7d17020b7c68180bf0bfa313430e462396722e1c3118593133e2aac4e08aa9130e27e45108a93154e28e43a783130b4a169c5528ae31a9e2a8a4cfc6230b262e1c59c899f0b32287c51b8a9d15360c4c3a78a9915c62a5c32e86d90c061cfc49988f918e9267e3118593170e2ce4563899f13b228445168ac9153e29143a783130b2e166c5618ae3157a353e32e873f1a9b24b469f89329a9318246a2c4df116934fe47c82bb0c0622d427084df15fe190436e87ff0f9e08e40d681a095ff07840ee8ae08c472e1c59c8d491342284c5648a451a8a34fc5638a2d0626)))) (q (q (ReplayFast.packedGroup 6 0x18ca40fc9e712ee2c5c52845e1949231cc56545db94fa12ee5e58ab0894703cc085404d92862dcc1c58b1f0a4e19740268479936226e46ac89c8809b0d7c4a1885d11ee06b44a082bb05ba34cc59b894711be24f45a28871128a0e341c7804d0ac217646dd8af30fde1e141a98adf10861b7c11e404d871a0e3c0268af3103e2b7c0bf859f0926178a026c38d071e0aec1af804d0f0a108c25d86df0bc6211466744238fea2b7c4068845018e02b405588a70d2e0d4a026c38d071e0aec1af859f0bb61fd43eb8adf101a224c42280c70d5e003c05680ab009a229c1a9869908f106761c6838f05760d7c19c8cf10eda152c2b08611033a21745b98b3711ee34cc16e8941035a2bcc3fb87d5017e225c40685d90bc2128c063800f015a229c003842315bd128e27e8a7c88472c7c293865d084620a43f8868f0f0a128c4aa461186be28244f687e115a627f20cec19d0c76184429389968c77149c4e8461192a2248c36b859d0a0a0ce42b0854b06be1db4678838d071e2b2c2938ad3156206dc4a086b510be2bcc3ee87e710a22b7c01582a7176608741098ab90cae2f32306c8f71a66097e0d68af0833b0ce42a5835f033a2a343f08ad5150d06761c5838504be067469b89b084bf34dc4ba419d92a221d419c856106be1db4678838d071e14b415d88230bb21e143f8819d06a609643fb884b121e08f435b819f16d225020cec785071a0e2c1c782bb06be36ec42f88590fba229430881b30d6a097c0ce811d001a003c31d8bb3105218343f6883703da36d231dc0830ffe20a43f4863b1b69067640c881b0fd220cc3fa8bb31b6a06740f6461195e61fdc3ea883110a22b7c487881b1766047415386b7001a06dc30881ed042936ee15d8d3305ba1f54055881b0239208e4a88875067215841af876d19e20e341c782bb0bb21e143f8882306a609643fb87d5109608f4271c00d0022138a411c38d07160e3c05a811d1032206c3f4883310461fd43ea8011176606cc699825f03da217c3ee8db58056084a6b8c2671ae22aac5168d0d9a1a36b61898c689a1b157c19c894310ba14a44a08d0d158d35c61338dad1b6a36ea334c9411ae1170e15d835f0dca0a14551834d0cd221d443d885d129223dc4a0876d0356170c5504dbb96f236e26d8c2bb06be1fd43fd881b1b620ce43b685650ace1fbc59dcd3304b22cec42c4db18576250c49e885d10e236c41a74db994420aec1af8aa7062636dc496892b16c221cc5a2876d069a1e1c346875b154936de5538a2113f626242728b1f1596195c32e8aa316ef2ccc5ea8d59171603c40768b770dee00740224db585760d7c2af8339127a21c45a2834f069a1e1c3c4828516f2342a6d9c6970479362606282e09a17167c2d085931a16205e2af833912862174272852d06be2b2c29489d114122b7c40b8db1061a36226d8c2bb12760b74061811c9b5b099c5bc8dac9b5f23e44264dad9b5a342c5104dad871a0e2c1c784e50a5a36444e0898713f2293c55383131b5236ae58f8acb0cba35645514da986260aec1af892d12562d845c0887306721db46b588f712760b7423b81ad018613b43f787f30f9e229440a88430c12047411e83529b230e2c1c2852914ae0c8e1908d9084cf099c19187511485369e2fe8a3e9b4b14a451c4da38cd62e2a6cfc89f15bd1f366cf88a50c3a0b1c3e64d9f8c0217fc3e5432384ce0c8c3a88aa89b331b645524323864636646cf4da189aa135c3e541a7834e092a072c38f01c9367e2948b7915893676432894f05ee30b43c44d9b907608526ccc75104cd365e2688a909b2b2294473861a9b27364c0ff85210b82267a6c9c1ff0872267a6c8c4e51a6a2b2a6c7c099013a08726c6c32107ad0a0614082890429362e1428af499eb0bdc6758cf501cd36266398a569b0f17f45454d8589aa18244534d8389a2229a49dc2bb06ba031416e432384ce0c8c3a8893b159135be0b683da933f007c00d8046927724ec53f8a2b158a16742c983131a8224ac57582bb1ade1e0c4cf4d8185ba04b41a7499f933e2a3a6bccc73151d267e5158ac5062631cc52c899f05ed35be5478a2b158a29fc1898d4112562d145728c7314b134e634e846f0d4524ee53f8a2b158a0c4c6a0892b168a1e1436b893b156635bc32b865d15761054327862f0c56068c69c4d6f94fe28ac1898d4112562d143c4838d071e1e144968b811ad624cc3ee8d6f1af1211640b8845047a0d4c055811c9af326bc6bc8a589adf28ac0d58d6f0dae28344ea86d90dbe2aec3fd8663109e193c15381d9042935e66bc87849afb1af46bb4d7994fe35f40688ac11af235fe35e86309af3105453f40d18dae267436c8d7915760344331864f0c5e07fc20780469afb29fc27e85771ade35e6507899d0db22aec5d68d778cc618b249dcac5133628344ea865f127635be3ad8ac09a831cfc32b865f0cba149c5598abb1a822a3a69fc5fd0d561a72687c5fd0dc2343a3f0c1b70cbe1f8447b4d17836e1882601c951167321744fbc2dd11e702fc27e432384ce1d4453f8a2b159227dc2c9859d151e1d0428d80df064619cc55943238cae1d1459c82bb036e0c8c52c838b05ee219462685fb11e527de4fb8c0296730c3469449f7945629fc39b87411a2e195c4fb88f38cd22aea311c28516dd099e3118267146622de51c8b790a52) (ReplayFast.packedGroup 6 0x237c29d853d0f0a126c34a83ef022a1f5c3fa88a3104211740bf84690bc514c60ce82670a62288450f8dd1070a0e2c50b8669180122b626980c3114e14ec0cb8b6e8cd322b45104531833a0aec133835f1ad22a4c5fc866910b22d444388b4512920d3c3c48531067119a65fc86691b572a4c15d835f154e36c46d583391ae221644388db49b57250c49e8b73168a2c7c3c387890cae197436b8dab195136d65a2834f0a621e226d8caa714ea155c19c8943127a2dcc5a28acb163e1e1c32b865d0dae36ae5c58aa297f30e2c5278b350b872a4c1af833f154e1f845508dab0b862d444a4893712522c7c35386571745170e1af8aa70fc22a845498dab11ee06ac2e1894316e62c7c306c65717f1170e1af88f7035a06ac15d82dd1a662a9c3f08aa1152627e44c389c1067e24a419c86a708ee15743fb884b121e36c42e1860d1a921ada6d8c92d163e195c31645c390e6170a6d5caa70716293c53a85570672250c5b98daa9ad306741338db11b0237444c189bd13ea333c6eb8a9b1ad221645a88b45129236d43c44d699ba225046b44dd7963e149c32b865d150634ec54b4db196f20e2c6d882bb06be373c2a88339128621745b982dd128202fc25d8dd5963e149c32e8bcb1ba729445438d591559373e54d838b149a0e142938d37150536c615d835f1b9e37444c189bd13ea29cc2af8339127a21c45a2834d0f0e1e245b882850b4236c26e8c5510b320ce45e1878897e7157c19c893d168a14a45f987889b9f2de46e44dcd88ba228c02e89a30025372e1948c809b9337245398a7d0aa2166419c8943127a2dcc5a28b1f0f0a2b2c32b865d0dae2e2c53c4dc9871a0e3c15d835f0abe0ce42948943127a2a6c4cb89d1141221744458b450b32134c47b82dd0f0a14ec45381ad01862dbe24d83ef15c106760ce8a2d1b5a2dba6e3c15b015e04726b8c35f05760b7405f833918d3152c27e4b6f9ae206741338a2d0c4631a259dc5fb0cb61872311ca8105760d7c3f08ab51b8e0d7c3f08ab50c462a022e1c0ab015a0d4c45a8283018106766b8852d04ce06745108dc91b9627e44c389c105760d7c6018aa71676250c49e885d10e22d1416e834f0f0e1e245b8812d0156170c0af8b6e96770aec1af83390eda11dc59d8569026204e41a782dd10ba21d26e4cdc91b970c4c5bc8aa69b930e2c5278c0311b32cd455345698ad21f5446c4c0394ea0aec1af87e11542300c6e3c94310ba0b746e2c0bf1795300e53a835f0fc22a84311c3390a962b4a0cecd710a5a099c0ce8c030c460c2c6dd8dc38616277c65c8527143a31cc69a85c50b820e8c00f801b1b7b00744674dbb8e8a28a2311c96d13ba0aec1af8d810c461e244a8894f10ba2d8443988f705ba0ce41a7834d04aa065405585610fe61fdc3ea882d1096206c0dd811d185201fc11e46239b0226a44ee82bb06be16842cf8dbd128624f442e8871168a0b741a7834d0f0e02ac3114d8b857624b44958b8110e62d1447b834d0f0e098c6c54c0385760d7c6dd8c0306160c341898dbf0f1225444a7885d10e60d3c1a68b6105760d7c19c8cf10eda152c2b082590e8a265c50487f310162b4c55881b705c202ac0634dc1803a23fa6dfc74508f311e452b4c039b7614b415d835f1b0236fc15d835f0672152c6de8c030f11360615d835f1b01184629682bb06be18446dfc943127a21744388b4505ba0d3c3c480ab0b423482308c2bb06be0ce43b6854b0ac22cec3088dbd0f1225444a7885d10e62cdc16e834f0faa02ac40680c69b7b176419c4dbb96f22dda6c0ccf1128624f442e88711b0136d62cf85a105760d7c19c876d0ac22cec57987f715be243c6da878712a2253c42e88731b760d3a6dac2bb06be1b84142834d0d6e21d442e894096770aec59d4d059a0a031a5bbc9ed12f625f44f7852d14fa0c4c6678b1f1596195c32e8b7714f1333e15d835f125a24ac5b08b8110e62d1419c8cf1069e1e242b085a11b7506761c5819d142e2f34600cb3514512f361c58a17070a22b619088458a4e208e69a8a1c833b35c4133819d06161d141338d71033a0c4c1c6838b071e0aec1af8a7d13a2282452b84791046250c49e894710ba21c45a288df0bc2152c422805915aa1f5c45685db036e0b845b4c133013e178a2edca7d1562176c20a80bf05c206ac573c6750c5d21162a583130716295c53e838d071e211457345e195a617845584ae788f228244e88a0b1332265c2b9857700e2094c5798ad515bd2116233805b062629f41c58a5708f21e1442e8a0913a2282c4cc838d071e0e1429682bb0aee01c456a842305c206dc4224ad58f0a1b7c4aac75b157d108e3fa8423101a0034063484586260c2c55888450bc605f415a83dc908b282c4cc84b9175a19d441bc2b50e5920a636c8ab8904729f41af83390a96207e569875b180117860db88f305c111e62c9859d18e62a320cecb7900990306348823c809b0e2c0ce894316e6013450489e5163e149c32e89f11ab22802026c35f057606744a1885d05ba02fc47b81ad035625046998b37128e237c49e8b4510e225141268b73071a0e2c1c7852d0bb62c7c293804d0cba01640958563018204cc096835308f217842f1849315cd17865b98b1f0cae149c2c9859f0f06020c3ff884b0f9e08f430488a707da1a6c35385e1103e31cc5438633882a)) (q (ReplayFast.packedGroup 6 0x76418380f312c9015e1c58a2f071a0e3c4f089ad12e228f457687fb0ffe1f944278833005634c4153805700b62b52576c66b0dae278c4b9848f0c9e07fc100893f133d2b561c6838f0fae345448c83610dce1ac43b648ab948228e450a8ad50e0e2fe44554ad5942a290432e8a3d0cae2e2c4b249a78bc2343452148ab8a5228ca40fc385071634dc51746238c0e077432045e181ca013431185e0902f0cec6404623945a188c3e08ac682fb05f446f85e28c472aac18985290c45185e2948a808c2318243e745e1809a343456445db817e14022e1c0a901cd12ee13f821a8183067c060449197320ce2234cc7313e110165cc82dc87d70ca4191c67f0e8d099e016802f05c10676397861c80b30fac202404d81ca1f040ce832314522a9c026830d14ae016453e8267153611a46e84267954e157c19c893d168a21c41af82bb04ce1e243c3834f069a2dc42c985a1050a205a02cc32314520674026830d14ae0c2c50489d1132e2a9c15d847900b22a6c64e8dd106720e141c7838d127a34d44458b45151a1e1426c88a50a762dbc34a8ab11a8e2afa211c6bd0c550166191819d145201644a78b610672152c1af895110ba0aec2f040598a5a0c8c514819d009a0c34553847909ca28244e8835f05761e243c2838f071a124419c8943127a251c42e887111be17842b98577134e094c2ed81b705c22b543fd8423115601645b44491864628a40ce835f0576152c40f894310ba1782026caa714520d7c15d8491009a29f45f9855f067224f44388b45069e0d343c386110f1112465538a2906be0aec2488c9d0672250c42e82dd128202fc25d4323833a0c8c4e0898713f2288418985c30a5a185c53a8db71b720e3c1c68da88b87170c6d5461789ca0c4c6014611850a342a191c323062632e4185819d0c2e287c3088dd08c2f0c4c6e14611870a2112191c19d06be14a41918951129e21745b98b6116422c7c3b681ab0c2e195c3538611143618cc5114611833a0c8c4a78b61067214a4308804d16ee19a2308c19d0646253c5b083390aa225445b984911bad0c8e0ce8323135225b44ee8bcd171e1e1c3c48b71143a164c2d08611163e17646398ae30672285c51289430c72349a308cd8106be24b45b083390eda15846c54323833a14a4191804d1ba22ddc539404d9b9236440264323833a0c8c2cc84911b9e375c4c189f5199d1246272804d1b0213940268610864713941af87e1057626bc3c4804d1b9e154419c894310ba2dcc16e80bf1ba90676072819d0f762aa20cecaed1a7603940ce83230a5229fa191c95116e60c8c189852909222b2a69dc0e51a7606726b1c6630d8e18b2687c5531a1d350655f85fd156134ee6a08aed12a22dcc6868a2b06261cfc29386570cba2a3c69d8aba9a832bb44a88b730ea228ac56283131a812bb65768d0d1551343e08a853c88db14f4236854295db03940ce8aed135e343452c8321135e29643c483850a4e34d45474c5b8cba358a410c6df18b5034605f82df035606dc0688ab282ff05fc3fa88209a1b1eec0724ce583f60c02576caed17ea2b12576c59d0b2633945158a8f062631cc5718a5915760e2c32e81e30e7e2bb46504ce58b3233943a88a1e99cb164c1898ce50e7e19743a88ca915c62a5a672c593057624ac5758751195231cc5718a4d1a462a5a494c2bb1251316e0db865f1a1d2e1e3328b8a92530d7467248b7835a0b7a191c5291435099e1c28322833b1eec56240e584ce03945228a15033a22dc62d8a39146e166468648b7916e28cc50a833f14822e1c4a8894f16e62d8449486a717f2306e58f8965061632e46008c7301e614741d183a5096214c25c3ca39146e166460d419d81ca291450a8b87033a316e4a88c5918b5354e1b0876d04b20d3268fc38f071a2b7a62dc7450616316a0cec0e504ce29145c38a39033a1764686c9af166a28ba65ec6b5124d18361608d1e833b28e459a8a2f071626bc5728bd10b26067451a8b61179218325c3c0e504ce291445b8a33170e25444a78b7316c2354c2a58a41142a343432f8cbc9aa7290450a876b0d4e2fe4686cb1f12ca0c2c65c8c0118e60e8c1d285c10a6133ee32e8ce2970f03941338b871489338e5718a3c997b2b4c51d4b87948228e45c38c1b935e1e2451783850642300669a896497f3195c32f8ba314752e1e50a85930b3a28d46398a2f19720b041c58ae3147a19740f18aef163d2dbe4a1893d111614f429d81190692126c65e88a6833b1dbc3b5836106c6067246cc59318e518366398a2f05823672298c9e30036007c00e88e0833b28e42cf85a113c226b44b8853115be2bcc357819c8a631b840cec75b147d0396133819d01ca28b46d68a2d06be306c19c85311502250c5b9885d11ee25040d58ab50c1a2e1c563460d8c1a1cfa298cd0d155503960ce82670a620c2c0728a21143e37441c2838b142e36ec510830b10890396298819d04ce0c3418980e511b237446a98a9a81cb14c4189830d01ca236646c8a4e81cb14c418587450a620c2c186831304ce06746df838d071e0e1415d8a9b193a265c4e88a0914ae0ce44a1893d1186222c5a287851a6a2a3426c88a70a7614f424d83ef02322b7c3ff80e50f96226467d85148cd3157c6714469871a0e3c15d8a7d153632744e88a0909a6166419c8943127a251c453888b168a) (q (ReplayFast.packedGroup 6 0x16943c244bd8af615fc2b7877512fa2d3a236c3f90bb503461c5838500ae0344236899914162b143dc84bd169e15fc3bc44bd9aca295a236c38b070a0cfc23684bd14b21f144a5c18f06420f74137838302a2133c2fc44bd86260d643f0838b097a1ee418e898d06fe252c0c78cab130b13342fc44bd8ef612f24a5cb4f006600d44bb8831831e0c8408744bd85760c4c3dc831d097a1cfc32b89b7169e13345ce87cd879a17e225ec7b90d8e0c741ac892d12562e045a282db035618c401c8b4f099a17bc2fc8593079a252c3c2446d86260e2c1c2846d0fc226743dc84bd0a5723cc52844bd870a1ee418e84bc88db0e2c1c2846d133913be3e2852b175911b61c5838d06b613bc236452b831a14aa277c3130576183c0db865f0e7e24b4499892b16fa2e043ee8b3705be2dbc06184ef0f9a22d441888510c0217ec686446d8f720c741c5846d0b2626145288751152a168c6398a86930b0e1425ec6750f721b1c3be89b719560ad41ed85ed0e5911b6189838b08da1cfc29286570cba374c1c286c7136e2cba236c7b906860d6c1ae8385057624b44958b8111662d1459b878508da152c2b78821152a1b1c25e482189a614f225ec985165d11b63be87510e9e1b1c54a8aaf138a27f426986df08da3452068c38500ae03444cc8a0b158a29f43dc857b09fa12f45a78779899a216a25ec7b90efa20845bd40d180ae0c4c06885930ef229fc4f7897d0f7212f45bd8ba10fc229dc59c877b169e13342f74ba194fe0c4c1ac835d06b60d0459c8a770cbe1cfc496890512f626d44f687830ea21d3c5398a7b0b4a34fc68a4b398f7225f44f7897b136a27b4189838f070a1d3c3a88a7b14e61df42d28cab056a0f6c2f6872d0cae198c39f8d4d14f11de62c983130ef21f8459c8ba10e7e197469d8abb0b462b8c5474ba1871629642c98313057624b45c082dd017e201454e85a31af12ce63dc857b17b91de61c583850ef1269630d84750c391de61ac8593133a1ee42bd8aed11c20c742f98ba10ef9034618982bb00ae034450689ed0f7215ec3a889f5134a1f844fe87791ab9269618982bb06b20d0c3be86c713fa06dc32f8d610c9324b439f40d186260e2c1c2805701a21f844d28a7f13de25f45248a770f721b1c3a78b2f06fe2d3c65584cd0bf217bc1e483cd06022e743948649053a12d43814b2f8f721df465582b507b617b4394872d0dae195c62049a586260e2c1c282bb00ae0cfc4d2877914b21f140c7832107ba09bc1c1857d01ae17e42f98d35100a042426380ef0ba91de63dc857b15da0c743bc8b3909fa254405f814d0f0a0b7436b8b51126e1cfc32b87250e4609bc2668070934b0e2c1c2899d0af626924ceca590f8a23ca465c2b50e5122de2678b2e81a30c4c1c5838505760d6445b88cb01a22dcc39f865d0cbe36046b4852d18b615ec2be8775133a2aec5598bad1a21316e68589a58f722bb418e877d16f6246606b84fc91970c4c4cd897b166e1ee42bd8b510efa24dc363873f0cbe262a45bc963134a27544da87b90af61df45bd84fd1043051c295c3db0e3a17e2068c9510f0a23441a1835b06ba0d64189838d07160e3c1c285d71b02034439f865f1ad2353c68a87d708da232c26c852a81a30e141c583591b0225443c288d106860d6c1ae8313057624b45c080d11042347c68a880908da138426f80c7116e1f2a410c3130dbe126c29f854b04923542068c92d17022df41c2838b06b236044a8878506b60d74189838f057634c46718919104233ec6a380d114b124661c6838f0fae24643c2835b06ba0d643738c5b1a4d360653f8a491acb1ee44794d318f0a1b7c15d8d65125a2e041898ce31aa206dc69882de9a9f1b7c24d8d4f1aa3342c5698d509a4f349c6b4cce31ad135966b28a7e9ad334ec6a3c7b90efa1d443638a949a772a740728ab29a6302fc67d4d2794fe1d445394d0d83da0a9c10a4d0b95a62aca67dc4fd19c715ec2b58a9c960f2c1c16e4ccf832a095411e4c81832e06ea61dc7c31499306e3e18a48980321d44a88c009807066410a47c38f862cd2600c34d0d1a1e1a5fcc4f305b9209e0c7882697e7152c19c4bef927a222c29d494990f62522413c321104d20162b584fc8b5b20142d64bcd8f862de25bbc8ed10992dbe01d803f138a2d9e0db82188da31b445b34b699b1e06dc4fe48f3831e0c841ec431d863a23ca576c035007225f42bd8502863b028c053831d0bf1269e0c78c4e91e7028c05385f691c315ec27e48ab8fca00aa13ec02b043b087410c827d054d207e2a1853b023204542aa8af08bc30aec1ae8d88849306dc47982de81cb15ac569405781ca1f0402b41fb8ac6016e1b1876e80af269c2f08a451472039402b88ab0b26167451a8a41142a2bb440f892b15d62d143c3805b145e32e465081e319c5016e36b805b147a1b6451f85190a3610a421680f501ee238429881fb055e0e8c12482a095db33ec50a48ab80ae1e244a88b731156207e60d8a4080af28e402b859d103e28d256ac3610ed9016e4f1866b08622fbc61d852101ea238202bc38b145e0e1450a88ab00b624ac5a280570f09016e520805b163d015e1c58a2f070a015c02dc30b1801015e1c58a2f071a0e3c1c28a4113c226b439f892d12662d843ee832100ae1b8c3fd87e5109e00ac02d821b0432096c153405b945e) (ReplayFast.packedGroup 6 0x544cf4cf3802a364a603c015180d023600a808c811700540454045802a0112047c015011d011e00a804693b700544ed4049802a01224a6c015129932b600a8cac975b00545d64cab802a32aa657c01519e5301600a8c0496f700545bd4b4f802a2d3a58bc015162d01c600a80709647168c3c2498988fa118a47fc26b04951d2e1be83bd028e0ba2194c14707b506d63a68753076106be18782b9195e1cfa019cb19124e00ca0acc1e105021902054c1b5006706bc5784029863e0e6c65b401983620af416f4017863e0c1a00ac019002e00540ac88ff015200a42928027006614a44d3898882b302a40ac874b131105660148019002e00542918027065205623a5cb230f7e1d2a591c32900511a063408b22892312445904d178e1217d2680c66d172131be15d892497bf169c3c44bcd81ee0c222d4c5a917652dfe1ec871f07a9268636c87869333131c39144a38b461e220acc4a30051055e0ab81590f112646190898d81e62e4a4bec0f316fd25de14d820492e7063c1ea419b8a961daa0c9c19b03260b6a467c2c509ae22d2409c5570edd097e24e863e82b7203c07340658e6a078c68040398a9617ca01bc1b304bd00a60148998806b10143b64029805200d401b803912e60db41764039805225dc03289a10032005c00a815b119e204c4c687530072246a43fc6df0ff500e601c803710fe35ec4c8487f861e21fc58f893311f200e400c8017002a00dc0f189d31afe238a43fc039006e195c31748138032005c00a881310fd25e624d854282c70e4c17b81630f1125a63598d1712c711cc3b548138cbe204c3cf830f163e24b45b0876b0032005c00a86a90eba238a409c30f036e0ae432f8b1f125a2e0440982de82b71a0c0ad487f8ea6246a295c36b0faa21fa034c7bb17bd00a601480690032005c00a88ff123602a42948989031e1ef401a80330a4a009c08380390066133c69f844882b70cdc69440a9802e005400c8d3080d3005400b80190052319c48d402992f225f44bb8065005201a44b9402993420e2c160896912c6006400b8029002a0d7c2958bcd11fe1e7c05482dd10b221745a28aeb10e2250c58989af16e20bdc675834f1aa60ce43b681630ff611dc09887ee81530d7c1c582c112d2258c4098339181e250c49e8c59168a21c417b89af16e20d3c054815b0a1633d2409c019002e00542a584f3102514ae01a8033061614aa4bec98912fa26664cc8b798f822de2034c035006e025a032c0690f2e01923d7c3e308b501963d98035006e01944b98097865a0baa033c86b05f1019600c8017002a1ebc47f806512fa2622032c75900ce01943a682cb070601a42de85bf012e281e0c7878d855e0f6a034c78d0032005c00a80690e9a246a034ca0713121d8c3d9879b07520eac04b806500d21d5c0c78c6f098e17d2503c7b31aca25f600c8017002a351a1b4c7d510fe0da23c6c74d0f1a1d5c6b08989140e25f42948d6596f226626b0c75700ca1e4c3c6874d1ac201a40c485f318df31bc2c74d618df61be404b4ce7871e339a6a8c1f705560a826a7c1f507460c1a6a6c39119d61e1a409c8131239351e2948d309a7f145c2fb4d29806600dc6944d3b899e114261fc65f036e30fc39f4d3198de2472694c2b70461349e32686530dee080a68cc5ff0c021f1a3bcc1b70ef1128e01a8033094534361ff83fd15e1342e452893c988f06e46234cfb83c6181417c80e10f9d338e06c82e898b7107420f8ae0987721ac39a4c1b87e210ea5fcc1cb0c592ee63ec885d1743186c5c2c73105b52dde235840096732ddc30c491593f6007400d8914966f07646454b3586ca1ad43b64b2f8c020af445a49b780822bcc4db4aed865a2ee23d7c7af16f126de24e816515bd252e17b828705f120fe27e84ff02a220fa479c04f089918963128627091922b632f873e84cf007400f804481a3015c19f80d10ec6099c3e2835f07160e1445687e111e522b64568057067e03443b182670f8a0e2c1c2894b14a123ce4a58a56915b03441338057067e1d8c3e284cf0cea2bb449e8b45031e17e42fb81510b260e0c3c286cb1a3114ae0c7810e89df05441c143c98b4a2eca133c0d106be0e2c1c2805704ce0f243f084ee87931f14295426787920e2c1c2805704ce13be3e288f284cf0c4c068835f071a0e2c1c783850576015c5768943127a21744458b4504ce2c8416e8bf903561f1418e8675099e18b44db84ef175a052c2b883d90bee164c3c28321136227944568a4c95db015c3e284cf0672152c42d47e186261f82470c6eb0c9d1dd60d58b208793015c3e280d106be0e2c1c283c90a5623843f088f28793015c3e2838b070a0f243ba499d96c22e046b848f391e6295a470c30b031e0f6245bc2bb06be27da3bac8f314910f2633a84cf0f8a0c7445b80330792063c39685f9056a15f42bc80708e2b131c2f744bd8eb611942a443c98f8a0c745d6857d09dd034602b80d107921efc1c58d2887931dd438a84bd15da0f223a2c3f909f50f263df831d169e13342fc83c90e891c561c587750e291de616f8b4b16751dd63df8b8507160aec59a89b112ea279452987510e9e30ec52a84d30c061b6468e88a5114e169442c88d1120e347c5e48d3312762bcc2aa84551a720d2c2a047158f7e0c745768c1b11c215ec3be8b7b0e82051c38a85f88bb7))))) (q (q (q (ReplayFast.packedGroup 6 0x32b602f8cac975b017c5d64cab80be32aa657c05f195d301602f8c0496f7017c5bd4b4f80be2d3a58bc05f162d218602f886080e3017c038436984ca0da2580c4d509ae2c02577c65d03c62bbc39f4e058cb206e458c826505b5380e33586f5085e1942700c6f313e6193421780889bff17ec32c86189bfb017c2bb857300e137ee3a68751153d36d62fe8db49bf309cc0ea4df7864a34d26e0c05f003e37026fac4b1096a30f25fcc05f03962fe431784891af537ce52781e315450dde02f83769be309dc13a82ee9bdf03546f6c32d05d1345e3838d169b7b1e846f04a0b80be007c6de487d80be0c143298a0b0c9d097618681e30cb617ec0db861d11ce23c458d8aeb10822d446ef864305ea0be40ac821505b60b7c24f816104ba04dc3fd887c9bd7017c2bc857d00e112ae62a8dde88c7017c20a8ad30c5618bc4ca848b04ea01c21fac4ab07ea118a595c16f165537a62f987190be1379e2ab876a9bcb196451e4dd7885a14626e8c6d9147d27ee34189fa9b931f146c54db7831e17da6d8c8430fdd364e341872c9ae30eac1d485309acb0ad41ef4d5780be1c9439182b5099a32ac5a7877c9a9f253c5724cbd87160b0417e4c9781d2022a642c1890be531fe02f85e9031a32bc39440b38166046a63dc1f3045931de100864e98b70e2c623c8b5187f253c3c54c3798ee280a612c4b1011116ae2d5878902c214525f3cb4511161e243c2853b0516126c60b49bf8bfa26fa5f1ca31058228ba5c4cd0b0ed52dde53281b714312cae05d8126962b017c00d80148cd319a453a855715252bfe078851a9237017c00e801f0036246a509c43b141f113422784810831282e0ba886093ff013c11849fb809e08ba4f7c29d010927ae07b851a810b017c04240d1859603424f1c7a11ba10136165804c93871a1c4e1458b8d5a311a2c3c58700da162a40fc4d3103d277e1b38d6481a3082c06840a9805e02a24cfc04118b525360178c24809b1dfc0264927807e2bfa0bfc313187d026e04d817e91ff263c6ab48db8cb6249a444c603186d205e32d8cbc87c71bdc6b8433b863e353a14ac3e316ed030612c80c0834f0a540d3431d834a23fa124c44d094a1142053c05f003a006c00f88da814b2f9c02f801b003e00744a6408980be2e22042c01d133d017e02f82491415017e19d8089141e0c744fd80850d4e325c02f8ba313fd022619d80a7014a02243dd872c8ee30c5c1d383008cf70e2c650433b80be31ea050c0f306360c12044c05f13fe1a9c3638a0f010b021402f89ff0112282c3398b2a810b0224505808506763722044c0851b6e27ba01ac35f006902160508a0b010a017c4ff867b0111028e2cf8bb28143021419b805f13fe1dc404280a10382222406680a28143021419b808500be27fc05280a10cee08c23b8c05f13fe103c6c985050ee213ea3f1c35f0ed9022619e8746810b277c0428249190a282a043c26104ba0852042c2491416277c0428c7f13c5021618e89fb0f4a021c042808906261cfc4968b610eda1dac1af855113d61d7c46647b783b22d4a033c06711f9092602f881713fd017e1248a1300be1eb402f87b70cfe2c52051c0a30142043a3e4c1a503a119e63f2802b0435018e0798b9a80bf092450987b314160924509805f0cae19e458a405f94161edc02f831d13f614a40318da913dd10964a1876c80c323b45f1405f8492284c0448087010a14c4212831d13f6283c3d2805f066e277c3e4864880bf0294051806100be36c41ef47c997022d843f18249142625043e4876c9ba707c41804c8380420372625c33101b2088a5d0cb7d17022e823f1c2490fc6284a3dbc2490f6d2c561248a130c1e029c052872b0dda2c523e4c9eb06b21f2261cc2b905f12f961d38c0893e71bcc5f249e78dca2c4c1438dde849330e44958aeb125a2e040448087010a37942988b7914160c744fd80a3014214a4293806313de27cc6278c4b13ce0ae464183370492277a641c0a501460284086810f01be374c64182f698732de4505831d13f61e8c61c85290e7e149c4f78c4b13e530e66f28b791416183c03086570cbe277c19b8dd7187137966f28c7f13dd37965bc8a0b1b6f0c746db4de398fa1e1a6f0c55f0ed5375e6eb81d49bbf17ec3204ddd8d5217f4614861b06b206ac1734ddb8aa2280a6ecc1a303a1375e05280a10462068c1174dd5846208bc0d181d49ba702fc16e80d913c5373e2b3876e9b93028c050805f021e043405b80dc9b8719ac3798cc29b7f0c7c65b4dbb838a0bb26dcc6e516252b663338ad89b27364c4f94db78a5227ea6dac6a90c351f8e05380a50d4e1aa43f147c9814a028c3e44db187ba0e841c14dad89b233542514dab821e043405b80f89b53036427e4d9d8c3a1cc416f4c1b889e306c2284d938a4e27ec18ec7c50639364618b82e89b170adc39245138e66144a6c4ca4714de327c5344d7b85d60b9c0a68d7a9b030b9c1bbc37506ee01c26bfc2eb05ce18b4317814d091235ee13b80709af3122c0a880709a0f137c683413f8a921d7c0b3813f024d32fe2a1853b02ba04c465f4b858fb221745c2861c9ae319b46b4c1f70c9d35961af8365072a220c3f74d618f76351e15b872c9a7f133c3e285f89a6300c401786209a53017448886b684cf18545c24015802a099a368c0150da120fe00a883e933f) (ReplayFast.packedGroup 6 0x1d5c32b866b0d0637d21dec7bb0e5105061df83bc817302e40a04eb190f61cd21dec3bd0bf1329633f8751087e0a6c14f86550eae0a44221838507f2195c394879d1d0e32941d18eaf1d62164c759878912a22dcc34187909d6b29fc2948aa89d671d5c7404eb18eae10fc1fc86570d0614646fa4ead94fe38762928a8e9c37271c5644ca5853e0a4422187290f3a0e8c70d8ca50eae10fc14d829f0caa1d441c283f90cae3a1c3418e1c9d5729dc752c5291541387673b838507f2195c22183bb05ce06ac7568eab1d49386e148829f087e110c28c8eaf15953296148829f1c420ee424087288a0f149453f44bd844229da093c75f024d093e3ec8618824f093c0fe801d052e02240938627035107f60bc81710979049e3ad867f024e024414d82970352008412784651c36110c21f844503fa1d5c1fc8291053e195c283879d0e51141e27e81ab0b2639dc0488385194a174c70e878912a21f64629861d14ca2ab45578a871112141c45380d9057628ea70ec091070a2ad430e8ea906160e8c0c78daa994b0e140d585931cee1474652878912a21f6430e8e1d01e606f47524ca5874603646524e1b9c3615220fec29f087e07f2652c751194a2b1c52d8ac9148a0d7c0d741278ebe049a756cab515862b1c2fe8eaa9d4b288c5568aaf14a22684749cc55193d049e12781270c4e3a4c3ad84648f23015c7478a6a883329742948a62824f093c221843f004a0fe420c82991d4a01b4749806f0042049c2a4875b0f220074148829f070a1d4433f801d03fa3ab42e98eaf8f8a1ca2756ce770b2606ac32b86830e52075c3ce8e871d562abc5118ab5155a387c64a4eab8b2618744738b450f1239967328a809d0f3a1c5634ea991ce23b45a289330f121cfc56347918042049c2a4801d05220a7c3c887289d4f1a145654e939d263a960bc81710a913a4e00e8089052e06a2127c3f90ebe3a4c3ab8445087e1054208875b012602541d88385049d386e0a084fc895f01345368a1914ca3a24534424f812a024c010865709fa05042578c3d1c3617042d8824f0cfe37d270dc4fd187a146433f8ea4849f07c418f824f037a386a752c6570d0637d4751c7c517b937d63a88d131cfa3a1c02b8a5f0a4e298a61ece9b01b6070c03844af987a37d42578548828305040934ea180ae29b2127c1a9049e089a74ace7d158e3a545644e9f95922b0464a8aba976f0aec5db4e9d8c0619026f9cdf314413a6e7108e99862e0b9a74bc43f0a313a4e33a8e929d2b1e945554e938cfe3a4a737ce6f14ed3a4e3af809305320084012841900da049c73885489d2318744e18a3f036e289a747ccb90e7d3a3655f8ab1137e2b121ddc3bf07761ca273ece8d1cfa2b12746c79f0f462aa2745c32d19c53a26354817e9d0f2afc5588ab9158a26845d589c2905320a455f4e85955e1b645564e83958e3a067338a809cff2a3c2938aa89c2b38545644e7d8f422a9a70acaab158e28b455a89cb148a1e940bf43338666385212ec2b904b939ee5648a8f0b3a2aa273ccaa30b3a2a2273bcbfb155e180c5564e718b8239c273aca8d0b3a2a9a568cad1156139ce3c48bab0c3139c62d88aca9cdf157c5504e6d9576155c54b4e6b80da01bc1c14e698f8a36da5a1c6591bbe2d0c39f4e678a522aaa732c5290a4a2aac2d78a90870f0e1c1c48ade9cc7078436e864091cb007447249858f8a2612730c481090e17e272fc3a307b9397615b866d045d396e0388e211c4931ee0df8c7a9cb3121c7104e578592229272ac1c705dd394e0788b148733020c44383989a1304546844e31886238c2728c66508c5393e1af87e312920d3a726c0f306420c1a725c2ab044d392607b83a5061138e621c83a5074638e2722c1f9063e19b47224e47969e1df2722c87d1b7d390e148872891cb006c00f88e4849f0ac41274e41874a022418b83a3162a0c1271fc4391c73007471c46fd8dfe1bf458a4e3d8dea1bdc58a4e3b905a1fca65bc6f30f661e6a18cc319196d38e621b843900360122013c01f0036007401340158f661e6c37d86f9002938de0388e35882e13ea719cb61198138c633886509c5f37ac27e4e2d838a0baa715c2eb05d224e43128e209c530cdc0c7810890ff1b8443f4b9386422e4a713c7a30099389606a82e884431cfc292852906162a1c550822114460c4452889a7814203cc69a893f17b20222110c30b009e2fb40c780f10446035411082ab05622c54038842d0b6e130c22484870be108860278bed01da063c11180d51c4a269c52880df0efe089c0ec822107aa0db465e8a649c4b071c0df807111aa13242148407089108860278bed01e2269c044829b085a130c1d8844f04422bb2711c73f0a4a14a41878a87154225f4528471f8e3e1c4c13c4e2186f60de40384e1f83b2078c0508a509c3b13ec27e84111c37035c038474789fa29da193c685064e1d1a70cc1c10c5d325636c8c9513a5385e2be8cae9c2b06fc1734e13899e06242fb4e1186e20dbc0384e0f8cca0292706c45515e9382e1cd8300982f1e1c5b88c169c130c2c1758cb89c0f381c511865d1559381e32c865f144935e6559865f1455017e02f8d789af7017c6bd4d8180be36026bfc05f1afd005602f80148da3017c368483f80be20fa679c05f19e5301e02f8c06803b017c00e401b80be006a00fc05f003d)) (q (ReplayFast.packedGroup 6 0x3afe2928a76987b292c219c525149102e633f843301723a5c56580b9088639a25d5c93f17552c2638785f6937f17b41ed45f19436078c52445c58a4a29e22a2c18f07b510ce3af8409086512f63018642888b0124022851e887f30dc51f40b98a8a02e209fca4f0abe292205cc67f1dea02e421f802307e604fc2f8443f88123afa05cc75101721d5c6078e9481731d7c77a8c0f0cae0fe43ab875b081619ac3418b090812101c221844507e202e47108acb0b8a14747838adb187a2c242c9843f1d8226fc07d84bc9e0f195c7838b7f0cd61a0c1968b089e0f1f142d883db055e007a782ca33036e286a781c4a7096a1ca2780c52515013bfe0f782a09dfb134468e4efb95d630e275cc6fb0f663ae277cc07108222b2a77bc4b1096a195275dcebb14553bd63af84329de729e4778c52515113bbe53b8eed8a4a2a1a219c67f08653bae1008300886719d42194ee994ba3b9e2928a5e9d8338ac62a8ec09dcb327c62a8ae495df29a45138aef14a936be5358abf14522ae453e8a57151a0b0464f860309a236ba771ca790a522a8a05dc0bb008939d673a8ac69b2f365c5404ee18b8a146276fc5e907b53b760388edb81ae38ba577c2c106222bba00bc045008e005a76cc26f07053b5e0ae811c9dab0d4c1a7828304793b4e376879a8be3110c2f84329829a0ca2768c2c114ad2c1e583873e816f02dc0224ecf94ca2b945284ecd94ce26bc5294ecb837a089a764c1bd03513b1e19b810a9d8b2b743f14ec3838e0b9a75ec5af0a310c265248529149d03fe18480ff06013ade076804488671d6c2194e87831234fa584cb091c2b3a5402b4b0994d6299450c81fd14da28c45338a6f06262c22704c35f06a52bbe1c58aee96132c2458f4c4981d60112584cb0916752f8e6248be288671d442194c3d9cca2b1a219cc3d0865144e58d8aeb0a26190a61eceb7181f063c69f4bab962a0c0a3c8c79d10b512be62a878a887f29ac5588abf158a295c35489af175626ea219c7571d2a10cc2c980b907f2195c2a28445087e110c33586831cee12bc70a8e87137e1e4439f8da915960c2c75a851d097a03ec5bf8359187a29945288e6f1d0a303a61ecc3d11ce23b45a28b1b128a1e246c48c290716295261ecc3d13860c4451344bd8e7e0c2c73b8593021e0ba41e883cd0e521b5c3c289510fb2316470484bc9c2b2b1c70a8da91cc912be73b854515b6344c75e84ae937f24b44958b7d168a3b044df878896b729b41c58a58937f30f41c589be88671d5c2198487123e3adc21f86830a3219ac6898e77095e388474544af9d2a12ba219c757017210cc3e284430bdd10ce1fc86571d2a3afc5ad866b0d063a5c73b8d1308663a1a760ca6d15762b0452c86d915c926fe4df8a64987b30f452849bf937e29a261eca55186226ea5adcebf1d2a3a5c689866b0d06104427e8e7716b612be4b28057095e29aa5adcb5b187a034c0224ebf9d2e2b2a75ecda915952cae24385491656146a743ca6b14ae0e2c7434ebb836e290a75cc2af0e513ade2b5891e9c13270c30e8abf144e06ac70488ac9d6729ec754c529154902e63af80b8852f0a5c14882789ce329441878a3a9b0f361c5434e4394d60ce45204db78ae201c22c8c0930b2102e633a80b88bcf1ed46db417186360baa05cc75b017215140b843bf9c420ba21ddc29f1c8505c633f817108861d5c05c8487087e146432b83f90aea15ac6898e950bce13e41c2866b0d0639dc74384af12ca38841df83b101261c0c1dd82e8877f121c1c283f9077e38846c845e7817205c4221843f0a3237f4222829f01220e8c46583bb078a36aa2c8c095076105c63a88170877b0ad41de41718172121c222891f08860fe43ab8ea902f205c400f867f1ce105c633f8291053e02540bc81710ba6179c39441718b260e1432b85af0b223a540a7814b02e20c2c0874ea9887e110c33f85191cd22b2a746ca7b1ce714945454e4f94fe2a3c2928ac481731d6c05c4c019342299c15d835f18021f8a715cac114b22aec64f8a2a9c370aec7274df5865a0b9a6c4ca671b12286205cc67501710bb671082ec9ba329ac52082bb069d33565408b778a4a2a42472c60319aa26823e1ca910a8f149456340b98ebe02e2232c6d90f1502e63a880b883fb2ddc51841279ba228f205cc1fd0eae049c1d8829f01720a443e284430e51050652d830f1489049e05c875703fa049c1c283f90cae0e8c3e181410b2616c4472801f0036246c46a8dc111c61e7c2fe86a91ce5050675180b881eb0c5c49c40b98eae05040fe812701720ec42a381fd076202542e984fd087e102428e80b7011902e63ab814103fa049c1c283f9074602e433580f507d639dc32b8e951a263a1c34184339b5212bc4b240f58b82007c00d89da81730fac0fe838501ea13f41fc80b90a9211941f9808f01a60efa07ac3a30a36146458a80f5086601220fec09303f9151e0a08095012211942a38548994b2b0436c8aba8a8f02e427e41418ebe050225bc1d304f10a664a7878882e33aa470d878912a22dcc39f8e8c82833294221843f0532049c1fc81410cfe151c0b880b90a321d5c1d883850cd61a0c4bb8df5096e1c342f783bf062e38aa6facb150e060eec1824141994a0a6409385490cfe1d5c0bc83b108860e141fc8e71003e006c0448b151c820c140a089db077f) (q (ReplayFast.packedGroup 6 0x29ac0198a411d8a1eaa019c99713a2282455c8abf0066295c18b8ddd11ea253c4e98b37134100ce35485fb193e23d45be8b61119e270c1418a0307fa159c019441f8dc6107c31f4c45862e0c0259fc8170d6a2cfa5f9c39d073e370259fcadd1bc1282e3ae8a6685c704e417149638036282a44fc05714c522766578f06912f27b4443c52513e109fe1408b1304fe0a1c10a44618d8202e423047c98a4a28723d7c1e10dca377a2ecc4770c3116b626787c50b5a1b0c46545ad80e2063478844618d8211842b6848c88b72d845be86b312c637fa1ffc041007e190a106c75b04190d161b38dce841b19d432b8e77068a0834557845b07fe16b432b873f06162b5c6458ce28b5b24b45be8ad70cae0fe463280b887ff289c55b8e770ea20ffa24bc26b0f910ffe24b892b168a29ec1ff8ac0892f1cfc79285d91d190ffe3c48385125a14a455287c507fe0c2c0c78d3f07b215b471043ff940a27343c286e51ce616bc1ff445b841a2adc33a8aaf068a39dc3a88657092e24b44958b4508b5125e2c98a270e7e0c4452a8c73092e3a3222dcac10b26289c32b845b18022a942ce8a8b0b5a176618887ae8b5b164c6008aa50b3a2a2c49988f90b5a289c32b85d90f5f31cc52a45d992562bac49988f903c6190c17d841b01be147a2d6c6570f06227424bce891515116e2c98a7b08b60c4452a852518e62a2a22dca7b126623e44f38593139a28142928a8b1d520ffe3e284cf16c216b4353819b0bdd0a0e1ff86b30c3108361a286750cae08345128aad0506176422d84968bb3195c496894f0e7e1e241858311070a294c69a8e1f1de5116e5be8b611386280c1fc84f115ae29e2141caad0cae14b422d892d0506125e3a88aba88b7164c39f831114a631cc7798c011cf10a0e2c9898f139228045be8b61120a36d44e18a03185209842a58473027601743f788a304422c4443f85a11d462a8a110c4990f5d08361a286750cae14b436c8221041a25b44ee82830f0a25446298889072a1d4451543958f0a253c4828b6112a21f6461b8db5138630a4588847304c204ec24b8c450f5d0a0e3a8859313ba25b451582830e7e0c2c6ee88f51112106c284851914390a0e496893312562df45b088f9168a36d44e18a03185222244f389a104c211cc09d89b6841b39dc795875106220c2c73b820d050627945f98a0c841b1b643c28c9512a208343ec8c531b6a187471583f915ae3c8a141c3110db239dc296839511ea253c44489a11e5a239c4768b0f05050e5618885930a5a2df45b08b3f072a29646398f23180239ea1cac9c3102e280c61484730bb213c409d856885071274284839505062c2c69c83e70842116c44f8896872b1274020816501061ffc4438899072a143c210884d07ce0d1c3514f2d8b26274c444820d0a1236d45478c731c552fce5f98ddd96fa2d846ee4f2b8ea21cfc4958b45134224cc47c8889125a2df459f8b610db22d0c0f18c411e5a059424e890503c6078401f80830ffe221c44c83950a1e3cac45a450f893a143c1f4c3e908413cb64f28a0d062e3772795c2c9068e249c1f38b0a844319d451183450cae088470fce8b15ae322e71084890171088653b822113a6387c776488d831e2d62110c8fd11f221ac4998220868b1d4433a8657068a27545068abb15662b045158ca514860c4c39f8c41168624cc49581e103c623e45a28c8b11110d1633a8657068a22345578a3f144e0c4c58f892d170225043af8a689d23224c2004e898b2616745528aef8f8a277e2b58bdc913b3104668863e911b39dc4ef8aef05e2139473b852d0db23a24354888d11ea253c77788890f0a142450e817f146922365be8b61120a3a446da8b3f140630a4588847304c204ec14a888d1126227402e80770f5d3bbe36c88f5129e22243c28cd188363342744c6d913fa27145118a3b06262c7c6208933125623e45a288891cc6322e4d0849d02ca034444243459cee0d1450289cd155e2adc51f8a2714f60c4c0bf81b7163e1a9c49987dd11f205642948aa51ce616b6296850519161b5c2d64c8b8f8a133c2d788cb1b6e17ba2d6cb1f12562d1449988f9188218fc589849d02ca14a42d643459cee0d144efca25147a3a24556434595de0bc473b86d90ebe2fcc5be8b61120a277c1a28eee97e723d4496894f13a61cfc4d081d90616322a4efc6d91cee2df45b0890513be0d163548e911b6a280c614869d1e0a07f41a284eb0e91277e51d89df14ca1f1426785af17e617ba737c5931c47133c73449df8db2262c5118a3b14ee2a847378e23062624cc4958c4111f22d142d08e6313be2682577c75f15dd3ca60db8db493bf1dac3b78a030d5e27f44ef8a3a9e4f10a40244f259d1a29ec2d78ea89e470c5c75a89a71d593c8672083029e3f09344a94f1d94660c3c5244e8f86be0aec1a64cfb8c0e33ea25dc1e1097530062b58da895df3a3c496893312562dcc5b088f9168a36245778a3f147a28bc64f8a1495df2bbc5128f1d156d2bbe57786d918022b940688a169e3b03446004f1b920a1a6a78cc6fb055e0a8278bc6f90e513c5637c879a8983130439443af875e0eb400e4bc5978a1e1a789c42907ed3c466db85f29e1f0cb472d4dc1803637026dbc56d1b6d3c361ce878c9e170d943b74f098ff6213c1534f07919601c277ac6b115e93b0655c8889157d) (ReplayFast.packedGroup 6 0x7343164f97823a3b527cac6af0d621fca471c01f003600744714f93830a37f27c8cf1115193e3e331864c9eb7006c7ad4ed38f663b4a7c6c1e304353e2e4ff81a304113e2608e83529f0f14944dc4b17962e07240384f8587ae0f747088e2104ee3e0e0a48382912b225421044b78ce212da289cb390a26239a7c0caa10f4a2aca7bfce070e7d3df60fb8f7b809e08aa7bcc66b00653dde5d68c6c9eeb0c9402782ac9ee727845b489dc9ee3013c60d4f6f95662cec5154f6d95662e5c55d4e198cfa38627b5c1c90451331e19b8cc69ed307143184f678a4e28826d5cac10bfa2aca1e5c3cb07a236aa146c28d06393b5e76b83529ecb0acc0e3823097f30cc45fc4ed987b23b641ee4f639566290c0bf8a2a843f0ac41ea821f04f11dde0c287769ad32afc55886a9158912de0fb865084a3094425b4931829613f237fc6ff1ad10cd619a89309817302c00e4c7d98fa1e127b0c4b1096a1932149c293051e193a7afc64b0e4d3d767ab808910c2193a78fc69b1e3e1e1a7adc01f003a11127acca3b057229427abc65313de19327aac6030d393d4e66f8bac9ea306342fc4bc38f122f0c3b64f4f855239ca0a3c14707bd3c8e7918a789e9b264c4e68a0515e93d2e4c589c513fa2bd27a4c209045d0ab615681f5045d3d1e3548a3e98bb31743c34405880a1dba14ac2950c3d3d163648cba9b0301ac0e68b1686ef0ddc6c082e9039a035403840b98c6202e431646738ce6108a676c2c119d93d0e3e282af0d7a1bc43924f41856207244ff4f09849a2132763c41300e11d0e2678742973f132c5cf47f18dc21fc2731c04f1d8d2cfe3d08b3e88b71e7c22d4e278bae389a6f7c37b1bdd1fc63d087f081a31dfc06849e7813a3c222f5c65913cd15162f585448f5f196c3d74e018c06398a4d3c31b134d355e3e28d5699e719ac7004035857600d2100c20119e50ef636783bc9c130aec7044e798b7231ca70fc7bb1c3d2fa63d98e78844311ac1104989862e2fa21f9c3f31311017e13b805e9a170aec2af8d0b067127fe19b89fe8dbb1b740f38e9c9e7f167457e4f3d81563b5279dc2dd091a216279ccd7f03963cde118822d0556082279ac239183d30be26e8c2e9aff07146bf4eb19d6232d2799c65b1b69019632d80649e63122c241872c9e5f24f43b94f2d85360822767cecf1569395e00d8e56808f068c0234f2b824e2912792ce8515693c8e53d86d915013c66136827307b53c4654787a515093c1e52c87a5149d3bbe2928a5c9d8b29b43d28a629d832a8c3d28aba9d530c3452040678582019a751c3a9075637026c1cd8315193a5e0e686308287050c03845d988e61762744ca3b0bf628f2741c16b02ea0432729ce530a3539ee15883d49cf31bec1d4879a9ccf26545d64375891213ea122c3750489396618989409caf007400f88d49c971ab446d4e1d831a17d2194c32909f937f619b83dc9be30ea478c4d1b888a03b428d40338eae00ca137ccff1a35089e139826f044d373e5198daf8a4a28d26b7cad71b5239647454c6f83de392a610c30f184100ce3a8868300652fce05680c6806700cc5f98ac70ebe29bc6b78e1518de3a0a6b7ce6518ff15ac6074bf38ea21a0c0198e2317e61d7c5378e1518df36a470a8dfd15ae03641968df101712fce0198a81158e22767118e668e3f359c72b87c6848b09140e1871e8e0b1d6c56140338ea200ca230c385188d0dbe0bc8d6e80cb0ae42fd81b7061a327c69688f4806719d470e8ab100661e7474a8ac500ca373c2da85b11b8216bc5468ab90bf61a0c2678a2908c22afc354836f14d6303c1ac854b0ad615b43b98a7d1c4224f42688a41091b0aec452436f8db20abc2fd865706de38441b68bf31b6e29043d588e716362c3c4e9869b0d3a0764229823305421c1405c848c88c3133c2da85b11b8211843788545113a15c469f45ad8f3a2232032c0331d2a1e7473c80648a8b0abc3788c7e80cb387456280331d2a19d45588ab90f3a195c0328abf0d52373c2d785b10b6a370434182af145215145358daf07460f5c18583170b5915162d88bf30a8916b6520835f18dd019670e8a7d00663a5433a8ab1157217ec3ce84610b5a16bc2d885b5151a370426882af0de231fc34183df07b639cc514830b070a0e8c5358a57058201922d6c0331d2a38743ce85ac9c270adc4ef45ad88c216b437786f11c26370270ec7511c3a00cc3ce8e951cf315ac267885a9c3f1b3c1bf877c9c3b1d4470e4915803e245270ece1f00661e7c74a8a7f0b5e3872739ce11073a0f6a70fc7511b9d34b65be8b811a5a22d26e7c0331c463a524c0c3850716373c52b4017863e374c4c080169bc3297c15d8a349bbf298c15d8a389b9f2d3c18f80688d73187423a86b8991706c476a4461899a1182019c683006531961808a5698ab1584359876a966f377c143878695ab1ad456a4aef8f8a2eea4efc337031e0f7a1cac14f00e1083636b8b1280671d445778713041a19d45588ab90cae14b4562875f14d61d6c1ca85930066277c73a80571d2e2cda577c75115dd300627a82de95df02e4106867515622ae432b852d158a1d6c1ca859300661d7c5358b3715de385259bcabf0cae300473a84fb0a96280c5b08eee872b2ae455f86d91412265c1ca878518aa3b02019ca7d0cea2ac45628abf0d5228a455c86570ebe)))) (q (q (ReplayFast.packedGroup 6 0x21e21f9c177003d0a363918725098e0fcc14686a48ddf1bbc378801e97df2fbc3b54bc1861a2f021fdc7cb07f62bca5e0c2b90f562f0457d4c3b858230ec6504f4982f2007a79bc0d71f453c9e3d0859918f13be6372838d0f0d3b262a88bef19813b0e52789af14c538763e28e1c9d4f1d6c1fa86a49a8b18146a24e8387560ea400f40a7837a029c7644e5d8856395e2048446886f10dc72ac5190b6e38f628e8ad90a3138de6f58e369bb718b431581cd082e01c2509ca130a3137063328cd89b2f09d40e84cd99ec23d5a665c76b159133161cf801e997705d40844c7b8cda0adc11443199c820c621e5c32b186a38841e54c6f8d8213343914c4b9c220e7c1ed4c3183f219b44704c2d94fa155c54d4bfd8dee1bd400f4bf983c62c9a1f7c42f17fd067e43a88d112860d3c1a6853b0ee6067c1f7846f04b2342225bc5c70b9210c425b801e97db0c6c69a4be58d4e31b25edc6f31b452e8e3d885b90f352dae5a28aeb16d626ba288cb4515d626bc288860c96d730b43064043809e010a58ac67508c5080e0d182029607134c5c449db993e2c0c24e49ab8362003400c82db026e34124cfc67d17f125ae0788b3292c717242e3801e923b00f401f8c39136123563c2828b0f1122ae196837d07b11e4619b8b6a8c47046476a408f8cfa2e8a046cabf0eaa2b1a045c08f011a022c00f4497892e0b9a298c65f1e5114ae35883650ed912ee16f82db026e0994295449d8622078c33d444d97661b8c24e864484d324ac57581e3062224cc47c865d0c821cc417c82f502c2181432286230fba03844cf87c7115612ea053c269045501263d28dda8087133c341844e804f0adc3418cc2803f2de400d401d899226aa00dcdc1003a007c00d8043123a149401340439b82007400f801b00922c54021851d17b5010e5f28dc1003e007400d804313b625aa021c01d003e006c0248043014e133c224402793b6009a053c0a7089a007400f801b00862c5427c818f020d11361fc801f003a006c6d485310cea110c34188d512c60c4c0db8b3b11da24cc3c8844c97cb370400e801f003601240218b15089e133c28e896a889b1cfc32b801d003e006c02480430cb2395c226844f082a133c48e852912292f6e00e801f00360124021896b099e19ac2274bb989b6182445a4b9182a2163a240c481090e17d25b2c57919b12d36540855f15912b6628b81771ead284e7b08f5702ee14724e5cb331b4603c471e486188ae1b6c34d471996ca1cfa368c9f50eae2842212cbb908491a163af8a5e8cd301ac2c645d3846e0d3209fc13f14b117363ae8aa48877365c3ab80e9887603a453845b398622962225c9cb1591111654a8a9d0d522a6221dc0e919890a4e1498bfc884f07d45f243d38ed61dbc237812f06d10f2e76180708667296c55e81e318710c9e0e6807085cb19a454e8aa90a9a29fa10fcd190c121ada0eac60b1169071e2088502837f05dc156410597222b641d28860810b01c43688cba808f013c19b8faf056e39744ff8085030a011c13a826b04e63a0c10f4047809e011415b83371cba27fc0f981bf030a01c40ea81c7008e10ac205844b05ca3e4c1ef8175029a0412172c7191659071e19b80c9199506fe036806f099607542098bad1ebe112a07cc337009e3e2c1174045808a0cdc027810b17da03e466380d9019606141728327037e0ccc0e383cb038e0c9c0228cc7030a013c19b810b01b219c47ce8faf003e283a1e5cea7183611342408f6500e1071e022804f066e042c06582e5198e061419381bf066603645f68ea7008a331c02783370216032c07c82e5064e06140df8333009210ac00f833b18363cdc0e384cb00e10cce28f842908890c9e172804517ae0c9c07c804f0ce210bc22784bf00e2071c15889fe864f02540228cc7030a0cdc02784270d0a0c9c2d983cb07a60ccc7a44427808a013c19b810b01b22fb456542e5809e0b943418c8685cb01146638185009e0cdc08580cb17da0ab40df8f27009e0114663818517da0b920dfc1bf18de0072172c51d055b17343ab85d28557171c28c40f9866e03540c5822281db109c22440458d060112074c4d309a22a0a022c0e9066e013c022809301e203bc0c28f39189603b40128a1281db0cdc0228185044603a4077804f02ea3cdc17288dc808b03a419b804f01f2088c72a818f03162d340768b15085a109c252804508a200840758f37038e3be2076ce5501d20cdc02782ab13fe08bc0df81f5087603b42148517088903e60748337009e036406580d501f62f6c05b8c7b089a109c2148b15055a03e25edc025037e35fc5ed801d008a10b45074c7b816e101c710807105623eb2074c337009e19c47d780e9162a10bc72a844f019612a45c88b8b01f103a63388337009e31ec0748175030a022c111842b01aa113c22684811c4239ec0384faf83ee0aac1174fad9f5608bc1ea82ff04113eae04a8091055608bc04483d49cab0cdc0278223089e11340c584811c423954038443b84120254048843a808b011407c8fa9837e07c4116443b8876008c07c4ccb81d206146654fa796fa36d40d8858b16c217f45018c290bb20b441b388b50fe6341c2b44fa5895212d42fb4fa382a213f27d0c4d3153d00d65358035148137f61c2818f1bf93e7e20d81d90c8d3e763338bf89f3709c413b83da9f33) (ReplayFast.packedGroup 6 0x2f22388c1890f8a1c442668c4a8b7f16fc74f4d9f97fa1a9c335899907d6149c6d1891a87db01442ae8719025e14fc29e83ed09361a2c22e89cd1b3d3fce53486a914c93fc635986af155d3fbe2db85bb003d3fae1818c0b8dea0fba181c32118160e8c1814c0b8cd63fac217842b01de302c6244fed8a4e0faa7f5c0ef0cd62ff43264fe9898a113a78bc7b31e2d3f9e39288670e053f9655686a9156d3f8e3b181bf1fba381c38c4d478cae351c7034fe196f235a27efc6a7133206243e284cf0e5a17e45ebc2b51bd526663e28bfd13322f5a720c6a70f8a390421c8bd71c722bfa74fc3ab196d390635385191c731f142db85bb17af2ff400f82af0e49075616181d48a072ff439343eb9d3e2a82197c32f155e1ad47a6432f8d621aa47a541bf861606fc3e4832f1ad20c442d98503127e2ff41f58eeb07de007a1f5c503037e1f241978d69062216cc1f5893f17fa1a9c7208bd70251323e71083b509812f5e19783eb06161f141dc8ce3159606fc3e4832f1ad20c442d9850301e638e428e450387d606fc3e4832f1ad20c442d9830b0d4e140c5f680a112ee068c64780a117da25dc0d1850701e62f5c1da82e697af3c0c5eb4503837e140c48d4fdd9f021e9474fc6a91549140e18581bf07d60cbc6b487c9062216cc39e85250a4e0c8c7e38ce301b20d641bc8e211bb210441808503070a0e9c2a58deb089636646f14bc9923614941914a058d521ad45028667156d246e54586a9150d0cbe19783eb837e1f247a383131ad21f045e4432394f61aa453b41bf861628ac0df8a4306260c8c6b441bf945606fc2d98311065e35a20dfc30b07d635a40df87c512360ee46718eb492372fb473f41bf86160fac6b481bf0a0e3c84077891b01d6063c73f43a387460e9400f45079c822fb20dfc1bf07d635a46bc86a70a0e3f744d380a117ae3a540ec8593096a04a474f4fdd87d635a47f08fdc8a0f06fc1f58d691af203cc2834fdd951e1314225830b07d635a456086a702521c8c3948abb006611142d18fdd03b20c1c1da8ce31d59141e54784c508960c2c1f58d690d4e3f843948fdf03b20c041da8ce30a0d3f8625a888d1cfd3f7e2628d6915821a9c094872300662aec22285a31fbb1cf464a41bf86160fac6b486a7074e2e6c49f830117da06fc04a86f902de39fa0dfc9ef12361e6c4118eb90bd206fa7a3cf4714753f6e3e28e2107b20f5c0c68fd9856a01c20b7cf570f3504a633584c50e450086094816f004104a605d816f025110f62f2843d09f519be0c4866e976739a475c8f5684bf2ecc371825e9faf21f41804fd5861e3f4e15c81629fa3063c3e2879098e331c44784ebd88623af279cc67d1e7139560d88e55165d30660c78c189f770e9c18f83d68d7f0adc2678683004e1cb435f86c70d9e2dec6028dbf9c3a063425a8af586de3eec1ed48638b7603c4431466788b617ac57a41058cce04146df4e65857e030c16f4e558e5e1ccc69649498fc625247474cfb8f6a216a2e9c2c10f9e1f2c3ff83870ba5087e2188e54800b001410f4bd38e6233ea4edc73701a12606633898090c319744ed40dd8c062182069c7571cc9022e069808a8193032404540cd819a022a065c0cb0115008e01180dc8253008c0944021804204a22bec0d70afa2f4a7e7c75d14b939b67368a789f9b0e141ec4b4d969a2aaa091c1230115033e6bf80cf05d113ae397876b09d618627e5c48b07b20f5c0a5827100e13f2606c89889f8f03640b84f278aa23c9a7e2c2b90bf60c3432d8d549f87196c0f1883b10ca23d44a7821502c61ebc22689e696cf078c186865b16cd3f0608b8af4810301fc04086e69f7f0ae40db8d9497532ea416d4d99954636645554cd195fa3344444423b84762e2a7dec35906ad278e1c589e29f770a7c00f4fb98b322bf2706c4571c193ede15d88a89f6b15fc5a74ca7994e007a6adc1dd1ab53ece50f84d314353ec6037806b0b12387a7d6ca4b09b229327d0ca9109b22a7a7cece7711693d9e3a68ab49c7b024c04887029b4f286415d8a14817b02f404548a19b4e28ea337c3ab07b512667d08a8088cb0e2c232428f853a0a3c392423b8cde10c457184b51c79088624c823b1096228404185a704413d160c787c507bd080605080f3127e0802422c6751e89208e15783a907b9005600a8f9d002a32e418588451432015c1d38f671045211600a8a2119720c2c1cd8844879f1c9c1e787228f93289c3548a22802b32e418580150f8a063c0758c0f0f9237ac15a83df07ba017c1d2801f098e3c0c2fb47c9831e303c6b287c9143535966b28caa8f93063c0758fad003e131c607854b142a28ac3e483d9070a0e9c1cd8a2d14320ce449e8b450f123ebe2c98e688f9328ac0c780eb1f5a007c2638c0f0a960d6402f87c9070a0e9c1da8a2d1d5e1b5c6f14fad874a1f2669a87c8802b063c65c830b0f3a0054516879f145603ac49f801f098e3e8e6b28cab0bf135961bf8d649cbf15fc4c240eb855e397a00ac18f0f3a0e9c1ee82af127e0c0c00f80eb0b7a00527ceca210f4a1e8c5158f8b8e9a28b238bc18f0f760cb41be83df1bde0ad45bd8cab0e2d3d961aa86f10a813d7e458890a8e2f0df4615414786fa2dec38b814705d11aee48886ba819f033c04546d38da63e627abc5bd1ead349635e8d249eaf16fc00f46f19162)) (q (ReplayFast.packedGroup 6 0x2fc17081ab0171188e5b0835f0d6e188c4fc46b78f4a2d02311c62309b227c408289ed17020d7c15d8dc505ba0c4c18789dd0b6e2792311c10513da2e045b0835f0576188c3f187730f3a1e7c3d2854b142227e413389f68c471a9c311854b0aa227e435b8313061e27744f28677056e1f1460c886707451ade08289ed170222da311c6a7057622d430789a300ee01d4039805512ce0144029887317022d841af83390f3a1e7c3d28a1113f2099c59081ab032e35dc47f8d450e921adc48688430c461f1a133c313061e27744f282b7074e3062082cb6106be0aec082877306722de4504879f0da2134c45a826713fa212433a89fc84cf2e0439e826690932de45048b61020a0ce41af87730d4e2e0431681ab0e7a23da082c10510332de450441058aae27d42af89f917020d7c15d810509a213b44f882dd12fa0c3c4f2410590920aec1af855713ea157c4fc8b81020a030c16e830f13ca25f44434105857622d45b086d10f3e1f8c03a807300a221cc0828819108e04740608e08820b0aec45a89dd1346259c0298b8106be20b464088f7061e279477587cf0c0e2cbc0824eeb8bfe1814082c9fd020a2802640c615190121265b085570da21e7c3f1873700ea01cc028887317020d7c15d831301a20b747478bb7018613b408e88b5103621240604b918aba1c622c3c2af0f8a063c7a283dd00be0eea2a3c06f00d6163a286c587157a37ac24c85471722063c1b68a6f058214342fd88451569143651681e316f22b1c32e88b510ca23d417c864301be14345488eeb0211151e6f58a810a8e2a441748eeb829e032c038848708fe3c4a2a3cb790a8d161e5bc8ac7145a0c2c1898311148a296c77f8d13145a2de45638313148a0c442c38e210af23bac5404eff814225dc69a4eeb96f22b1c7758a5a8b0f28b45bc8ac70622296c1898a4502d22a042c38eeb8a4a269c5484b6396c61daa764cb79145a0c4c5634e7b8cda00ca72bc35d1da939262248451086200ca716ce2d1d6d37e616388a49b373bac5d54d93819a13fa677c6af19dd248635989210505351e54c855714f520fe06c883e98d3078c18681b71f8a366a627cfc511e92f3e05f8c690ee52816353877293d7062462549b79f4a1c0a25bc4b715c525ae269874892432b743b542278746007c73d81f5044d16de079828718e60cec2db801e907f0bac0e6883f05d1246e063800d1e7923762a88f0a8fe310c459980f11b8214623e4c74d148519060f980a68c7f15743f945b38312007a2d6c7a11286254467487f08953154426c8ec9088b1a545c443f1929e3cfa197c9631bae394a191c04f1f52133c3a1845107e2032c624810a851310a472b42878b7627aa0bec643051218fa0b4c31b19c502ee3b18fe1003705a44b584a9050e19647928e07056e195c222891b0ec6112c19783eb0b5a006c2d9817d01f227fc022804f066e14a404a809112423d641178323011227bc77f81d91bf231741c58ff306ae129c05d84b9819a042a253c429081223ca179c04f05e5006e143896b1c0e195c222891b0e6e013c6398f75189e321c0b6801a850f111448d876302d2112c19783eb050e2c7c29481bf06461a0c6b7804f1e8e0c3c2d982f398e6313c7ba8c8702da007a143c1690ec6112c19783eb0b5a12a44b58e77179e3fc4496893312562d8447c8b4507fe028c2538aaf13fa1ac457e89d3134222242d08287136e1f5c0fd889b110a143c17988b4894f0cbc1f5876302d2112c2d684a901462d84222891b12d62f3c29483231ade3d1c6788a0519ce33a47f989910b6511161978fec82fb01147384169865e0fac6c9817d17d21ecc2d6896b0d4e1d8c2538d4702d21cfc0df82b70d0631cc07c41698d4e25ac3d984a71a8e05f43ac8ff3065e0fac3b18757088a15442d6892d12662d8447c876f06720d647a38dd717d21ecc254896b1cee1d8c741801f0f361b5c320863f03b2106c72485210b6605a463188dd0f91129e0be8be9098a394a0bec32f07d61d8c3ab84450aa21ecc2d6896b0d4e164c7ee84b9094e3a0c293891b12c60abc37d87250cae1a0c0df8fe30e7e0d6449a817d07b53f7619783eb0d4e3ae44b18d938a4e246a5aac7c5056e2d52677c6b115fa26844db888896ab133c6c949df8aba33ba254c96b1fc90cbe3e2888d0d4e0cbc1f6cff71ead0cbe353896b0f8a063c1f68593065e0c8c2d68763089612a40df8c410dae133c2fc8799919637aa254c76308961a9c4b587c5031e0fb42c985ad056e1e4478189df070a0e8c0bc87890b66007c4a883bb16e6133458f8e21061e3d1a197c18f0f8a25ac3538e23065e0fb632b8e071a8e1e446c584a9053e1e64381432f9c46164c0c787c50b5a1a9c3b18fdd088a133c5d9844b065e24f44958813163e0d641858b55037d0cbe26985570b5a3fc43b18b4511161e143c488d5104214ec36b815d0936009c19781bf07d93f762d78525123531466f58bdc8b5b1d8c6288d690f3e112c7ee8ff9055e3d5c2d64ff98ec631446b4879f08963f743ce86a71d3e3fdc7ab801f031217dc3b18c511ad2133c7ee4ff7899e3ae27fac01f1fbf0eac7c94f17803e3a7e2638f169b3f196c15c81b705b6217c42c88f915d6318c3c08afa92d71d8c4b58fe0979316dc571496b9b3e2f241f5852712d6246a720c5bb15fd2f263358e411fbe) (q (ReplayFast.packedGroup 6 0xfb4046809102de0e143aa8e8f176e2afc11c82350232352457843ed9572188c55f88b50d7a17ec558408d8eae2de454d808f0f6221cc0468095091e05bc3aa8385157e3a3c11a8966811b023c3d88b79003e0f8c514808d05263d74326843d0f3502363bf8b7916fa195c3318ab11e520232133c7b10b722f720c1c54b0f621bb437986f90df61c247ab801f0bea060c5d68f9c839f023c3ab8b790576073c13386f307da212431143ed84ce1be437d801f0756099c1f68747011e212637d87759eae1be472943ed84ce1be437d801f0de6073c343808f0f622e041af82bb05963e740c483ed035623dc185831307ba0adc00a43ed8df63d5c37c83ed003d1d1e13381cf011e1be437d801f03121ec47ab87570efe2e045b0835f057621247d6830f0eea1d1a424c08f0df63d5c3d888868e8f10ec343830f05ba02fc2fb84fd0e1e152c31680bb0ee5099e04787b104ce0e9c7fb816e8c47243454d45e593a2265c5704267811e099c5d185b90f622fa41d586231eb5099e0e7868716f22e0415d82670e9217947ce8849157117960e78b790576099c45a85fd0d0e023c3d8875717022d841af82cb0bca198c05d8ab1152a39c43b982dd0a96155c05f87468bcb133c39142678efe10ec0478b8106be0aec3d888b71eae3ae42f285e909fa099c41148b78f621e6c7418e9f098e0ad41e08deb0be92126529830f164206ac34cc6750c59073e047875716f204144398b8116c20d7c15d81cf0eaa2afc05d8a99139a264c55786991cb21dcc5908a270ab615740dc87f30e763e7433685bf1331073e0478b7917020d7c0e781ab11ee1d5434cc7b1031e0b2c55f8313061e005452a83a70f21073e04787b1039e0eac1d4801f1eae188e74f84c708870f042fb41cf811e1ec40e78be91da61e6c37c88e307db18b43d881891611073e1f6808f839e023c3aa8aa4811f1a645c0835f05762de40e78aa7109228841898b21035a34cc04787630c462a84221898713821d5c0cb8105116621cc5b08d49116e1dcc357873d1a1222d470484d90d263e4429f8593119b2fa419748b7930e270408288730576156c2ae87f31aee1cec3a48aa28d33073c4248a2117022de45538313164206b469986231542261c4e08757011e065c3b18105116621cc5b0835f05761a9c35e8bad0ee6273c095855b1a921fcc684873b069e38243a488b5070a3b0434c8cb70b26150a424cb79039e2a9c3118aa1130e27043ab808f032e1d8c3ce810510e62e045b0835f057619dc15b8849070a0eac1d383a91d1e2edc7838915022e0464187848f10ce2c8435386bd032a1dcc4e78d490ba521263b1808f056e188c0e78aa10f3a212436483371f09212615b86771b16219c37d8f931229110e3ce835f0ec60b2c19f81ab11ee0c4c18780151e0e0adc0e483a71f763e0c3c841cf96f2023c3d288cd088621241858b6106be2de43ab808f032e15443b987a50ec61e74165833f0d5e1ac445b8ea3039e0f741eb814904e60e0a0e7c30b05960adc15a8a29039e0c340d18c64916f188c5bc8ab10eae023c0cb879d0576123c37c8967070a1e6c2e384b1151a3e3c45b496796f2265c4e8810510e63a3c5db8237022a3f02221c84916c20d7c5bc8757011e065c2a887730d4e188c3d28ab1132e27443ce810510e60aec3aa8abf0d5e110c2478967070a3a3c5db8237022a045c77a49678df21e6c2e38d77121b2a3445bc8b71571110e318862d0cee110c5148eb9061a007c49f8a5690932de404787a5109223363aa8abe90932d841af8b790eae023c0cb85510ee62e04590826303561a9c31187a51562265c4e88105116621cc357884909a6137c2708a7d119a28a40d68d090f963824349853f046e166c2cb8ade919b19dc319488786420e9c5f4879b0df22eaa424cb81164206ac1af82bb16c22de43ab808f032e15443b986a70c461e945588d770e922ae20cbca9b0f4a2a4a047c6230eae2de45c08b6106be1d8c15d87e30ede1a9c2a582e512de32743d9808f13ee1d5c1658313061e00545268677056e0e9c6c588671f261bec466408f8eae2de45b0835f0ede3274311896f0ec60b943f186a70596065c189808f0029065e1af8b611682261c4e0876f0aba13943f18477020a21cc5c082bb16420b7413187f70fe6212c405873b116a065c48d873d90e63524348890c8e7714d468381951c11188e3ab860f16c22de43118a9b15261e9442446238c1e2d841af86230aa21cf2311cb79110e1d5c5c08b6116fa0d7c55386230ee6259c0dc88f70e76162c3aa89ce92cf2d841af86230ee6156c2ae898713821d5c082890505761fcc3aa89cf0bfa22d42998d0704721a82311c60f0c4524366848352910f183c44348b789b21d22443cb611093188c3f1484384c638ec640473d8ee6188e3aa80ba8c2b01fc08e45e18d521acc35a810510e62e041af82bb19fe2cbc2ff86151a123b542f08db084cf0c2c5f5410590322e041af82bb020a02fc16e86230f3a1e7c3d28a1104ce27e2311cb8106be0aec08280bf00aa014403a807700a601cc3118f4b05c206c44d1896710e62d843f1876f185202ec30a88b50eb627d429a8d070673211c76a410586be2d84311810513da13f42a58773067202ec3cf87551421188e08289ed17022d841af82bb0c4627d4368879f0fc61dbc353854b09fa) (ReplayFast.packedGroup 6 0x98c082811d02721f54437880d16f22e0415d838b01a2210c18a82dd116a13b45f9413996f221cc5c0835f0ec60aec165833f0256158c0988929154e0d3c18587c5031e0e1476c411d818206ac5bc887317022d841af82bb05961e7c3b7811d0ac615740988929087a0d3c00a8385056e07043038a931cf627fa08ecb610f3e1f8c1af876f08ee0304131802f020a21cc15d87d50fe61fdc40d882d109616cc026820b108622d4302813900fe00340ca834d06a60e3c08e407f81822d843f1826306be1dbc23b8105005e1fdc42587f3105a1f5440d8873057606ec6148ed5016a047403f815d087518160038079001227040dd86b718523e5a2d9c0c1005e2d843cf87e306be1dbc23b8263020a1f5440d87ef10e60aec16585d70f8a063c21e88430b6622d400a8791070a3a3c5db8195016a14d42b4811d00f2359a05cc6bd0171178601787d50fe6210c40d87cf116a137c08e45b385760414060802f16c20d7c3b787e308ee210c45a82630bae2e0416e84ed0ad204e44ce89b4887b03045b0879f0fc6098c1af876f08ee00bc082887317020aec72c89db06262edc16e89291a521814276843c827303045b087e304c60d7c3b78477005e04141f1863e818316cc0468b7905760d7c5c088f705c202fc06081390ec63a543ce830b031e17845148109061a295c07580ef003e19d45b08615898e223442d84b50a96281439145e18ec602345bc80c11d2a063c2d982bb06be2e0447b82e1017e04e44e8879d061604144398b61056e19dc3c88111070a3a3c5db812d0156178400f8089053e3d0c7b58725157e1a9c11a82390ee6099c7178a7c84cf00b42b284ed04ce1fca2f0c18f0c2a1e422d9c08d16f20aec1af8b8111ee0b8405f80c102721d8c74a879d06160cfc2d98a57061a28a415b818f07ba16442f0861582ea38a22f0c18f056e0f7404489fa8b670aec5bc808d06be2e0447b82e1017e030409c8ab113a21d8c74a879d005a0c2c5b08b7d031e209c075810901de007c26385e110b6195c2a58db50ee62afc35386ef119636dc6f585b28bc32de40468b8105760d7c17080bf0ec6030474a88f702722ac441389d10f3a00b41858b61098e044415a885b0a9636dc6f587730b672a6c53e80e90bc104460c781111e8910f629a856882731d8c74a879d06160b2c189879f002a050415b88270c22063c7a283a3022239ec33b866d1f422ad46698abc8223131c433872b11d2017c68b40c197020aec1af82e1005a04144398b610fc61dbc23b81390182183c21e81110faa34a440d880d116a1a441a6835302ba02ac2d9811c8c0b2d843f18b7910e60aec45a80d10d223a3a088cb8105760d7c1708b610ede13cc08841c185960c4c00a830f0c2904465c082bb06be0b844398b610fc609641a980ab0222354c0ae838501821dbc09c86a7017e23dc3b182cb0c0a0c4c1878015018e201c40a811d0a5a2d040e086159fa2293a0e0c1c105ca184615b86078f8a30620e0c6770c5a18ac0e0840f189202f2302cb8105760d7c170887316c21f8c12c83530156354c3b7813911ee02345bc8ac70716031c404886d01a20c5221ecb8105760d7c1708b610ede04e43f1810510e613b4056843d04b2354c1a9815d0a6a348221ec0ad09da04e423b802d1a0903065c082bb06be0b845b0876f027200b406084ed015a031c5b0835f0ede1f8c23b808d020a21cc15d8807101a20543ea8b3504b2354c55a8353071e14d408e40c1857622d45b087e301761a1c5c0835f05c21dbc09c8477005a23dc0468b79020a21cc165843d1562271455a8d29062639c412c8d53002a30c41a98aad0156181c30287d10fa6206c406884b018216ce40980c6887b2d841af876f02721f8c23b802d020a21cc15d8b35165e1f543fb881b101a212c48d8ed50aae10f2242c5d70ad110f65b0834506be1dbc3f18873057613b406188b5023a057421e40c1871a0e3c0608f88887b3a3c5db861501810f8e5b0835f0ede15743f18477020a21cc15d873b07c510ee6678e8e87c7210c45a41cf820a2d841af87e30ede15740e78f9484cf184445a41cf88ee0414439835f0576023c39d88b4811f182c358873c811b02345b0835f039e1a9c3b9854b011e1ec43b182bb05960cfc1338f5707520abc21d830b07c510ee1eb8e6b1f090f8e5c089f684cf2d841af81cf0d4e1dcc2a5808f0f622fa4133832997d20f8a046c08d16c20d7c0e786a70ee6152c047877f087616e45f4832907c71be42d98d1686532d841af81cf0d4e1dcc047877f011a10ec2dc854b0f622e8c38a8e828307063c2fa408d8576073c45a808f16c20d7c35387730306152c3ab8763011a0f8c73685bf0eaa351c2fe83290cc62eb421e8f57055e330a21ec7b10f3638742638f5c87c7180c2fd8d470d7a0ca653b85571529023615d81cf116a023c5b0835f0d4e1dcc0c1854b0f6202341948be904cf1e6c1d5826686531ec47ab832907c617e21f6c5fb150d0f8e2a2818d175a39da194cf570752121438e85e90f623e6c1948070811b0aec0e7808d011e2d841af86a70ee6152c5c083ed1eae0ea47ab82af0f620f8c1658c19197227da1f6c08f039e2d841af86a70ee616fc2a587b117d2099e38a801e811b0aec5bc808f16c20d7c35387730306152c3d88757020a21cc4e88997153630b42ad855d04ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ac0828f4d013a02646da88f11082085c0ec8e0309d908ee3ce87a30f3e27e4506857b0d8e391a101c20b010a0f8c11d8a090cca2ffc3298bfd0dee080c27789f1090a0f8c1058085047619943298bff17fa1bdc10184ef13e2099c50444ef81ee147211dc665164a39444fc89ed0a4608ec4f844ed813a02646c7821706160c440ec89e507460c021f1c43113e20f8c5048b2513f2394429189ec87c70f8c21889f1090b34445d685270afa27e21f1c431112d0216029807700aa01d40288073020a3d3404289e1191a28241f18a0d09da12144fe44ed862606dc32f8531171a363a242cc8d1412198c317841513da14a44fc852513e210f6431843c88770a4c05243e3810a27846468a090626014c03b805500ea014403981051ac63d2c0db865f1b1e0cd641d875300a601dc02a807500a201cc7a685fd16fa18741fc8b8113d20aec69682df0fb627b2042c085066a2822042c08506160c444f282eb012f09544fc8229134e27c2042c05300ee015403a805100e604147a6809d0132025c21d83e3141a02147a5865f0bfa22b449689330fba086c0ec822913e2036405089ed13ca14a44fc8ebd13ea134c45a82c115da27a2042c66501aa1b4c04243e3812e10ec11489f1020a03644f6852913f23af443189f50aae0f8c21ecbfd170d0f8e029807700aa01d4028807307c63d2a21dc22913e210ec506879f0f4a28444fc85bf0b722fa471f851888770df46fa44238e9a28421f1c0bb0cbe2d8a082c66b020a0cd4504831514120f8c10f89f104520fd61968ce307e738842bc81c687c728244f6852513e210c45c5886319b21bf428f431584aa27e2133c52513d9074e133873e820b074c0828d7d13f9075e189879f115904164f0874f141a075c0ec8315107604143ae89e8862b06dc04e809904260c4c40c41d78cd623820e9c66b041624bc18a81d303ae068c03782750dd63a9c32842ff8d7a0bfc2114315841624bc33584230cd618a417fc6eb0eb61a9423e83f51ae5099e59e8d8e84ab14a46b789ec8453149406c89ec835b26f459189b8832b2b246528f6c823b0014189864881d3022c27e40d3831217b43778eae81830cb47a240b995022de456380d31139023e5408b790f8501fe5d686cb1db500161af82bb17022de40468039158e01fc5168ec91cb20b7455a80bf000a24ec5e58a80800b2e041af82bb011a00e403f8ec905ba02fc5bc8ac7145a396455a80c1035a35ac16587631c2a2764017810511662d8400280b90fe6341c45a808f0ee6152c2ab84fd1501023e0478d28817314b43e28ec905ba02fc2ad877308de2f2c24c853b0b262232002cb8106be0aec046803900fe3b2416e80bf16f22b1c5168e59156a0b2c3b18e15018206ac5b08a9f000a02e43b98565023902e635780b915850016046803917022de4563807f145a2a7c1af82bb1d920b7405f80c11ad60b2c3b18e1513b204145b080e90ee6001408ec8051501001601787f7121e1fbc0d68d67018622d4002803681d303040178b81011a2de401c8ac700fe28b46b58105153e0b2c3b18e150bae0d7c15d8ec905ba06b44ec85690186099c382407f84520474105808d16f200e456380c1005e04144398b6106be1d8c15d8aab1d2a1adc3f1876f04c611dc3ea8843103622d4074807f001a065476b4229811a00e415b8b79158e0b2c3e282290616050430883a30d060442114c35f018206ac5c082bb05ba02fc3e282b70d06063c19b8fd1022208a465d8088844b0e147e8413196aa017c69f411d811a2de44398b8106be1d8c15d811d0f3a3a5415b813105ba04b46fe834e8263023401c8b79023a0adc3b18e950f3a2b1c43982cb06160504308838507462edc08881151cf62a7a08ec08d00722de4563887317022d841af82bb05961dbc0fd813112522aac1a78141070a1842074cb6106be1dbc06088731d1e2edc0ca853500fd00e606081ab011a2de43b1811d02721e7474a80e914520adc01c8ab10cee27fa01cc87316f2063c5148791070a2edc5b0835f0ec6183c1128039026204543b98a9b0eb635a2112c873070a2edc5bc82bb016a046445a8a9b0bfa255201cc0c110e62de40c78a290f220e147478255032a2edc04689d1020a2d841af82bb067e0c54112815502f20bfc01c877285ff1acc2f04225831e28a43c8829b066e0adc04483b102220bfc112810c862b2de451481cf866e0adc4fd40e986be2d84459810516f20304017811d02721e743b1808d1d2a06dc0d98b810576073c18582dd017e21cc1908a57196a04b41c58e8f1562063c4e884cf111a19d430a8d3f1796164c2a587730d4e1cb415782b5003e36dc2dd8a9b01d214ec60a846f1a51073e5bc808d018204743b181391d2a06dc558818f0f3a2e045b0835f0576073c52b830d05ba02fc08484cf111a19d430a8d3f0b0e0fca0e7cb79018204740db8ab10cea0d7c5b08b7902721e743b1808d1d2a0b2c19f818f0ec6185469f83a30c0e0f6415a84ee82732de408e89d1018200bc082887316c20d7c3f1876f04c611dc09c83151d1e06541f1820b036e34a434880c1005e2d843f1835f0ede11dc13181050fde02345bc876305760b2c0e788b51c2a359c24243e396c21f8c1af876f08ee0304131802f020a1fcc5bc89d10576210c1f1807f11690c56060802f16c21f8c1af876f08ee) (ReplayFast.packedGroup 6 0x26f426c80770a0a00f40208f87136a149c4e0822711ea23ec47c8b7d115e24cc28a85a313b208a44e285fb047637fc1fc8b4913aa2d8439f830b0eda22d41ac82cd19c626b211dc23b06331d344ea423b8d4e02ec37684cf0f621c8a114c07708c5089e03b803f00822e5423189c4810b2de44e8808502d3149c4e04085810a1d444ea408596f2274404280e58a4a26d2042c75713b2021436c875b139902165bc89d10eae27643cf804101ca133c4e28659172e23e44a98faf0f0901de03b867f13a101de31a8737006626f426c8657007e00f40208527138219d44e28b9511f622bc737851480eb0d0c3c440738cd60a4a02aca5d14da204c5304053914a2e9a028c6831b15007604289dd003a282419e801d1412021466489dc803b014c02a807300ea01dc028823b1e96007432c8a0102d227e429389f10862195c509416980a60154039807500ee014411d8f4b003a19645008657045202144ee80270c961d0a00ec01d02d228443ce808513ba1d3450687a504aa27e20b4c227003b014c02a807300ea01dc028823b1e96007439f892d12562df45b08aeb06323d342fe81690ebe1d4c4fa8a0d0176280c30c8de70a960fe427d89ec82d3014c02a807300ea01dc028823b1e963d342fe8b61045207640b489e5003a27a4160867b05f222d450886d101be13644f88b570e9a27e40248a0c8633007439f892b15d608a40ec816913ca1d743aa89e90cf6284211dc08513ba0c643e283e306320fcc4f6808513ba19dc3e282b7173a08ec03f846889db24b44958b61168a1db460e8b12890b1c242fc44698f8a02144ee82b7045207640b489e5003a362c433872d0dae27bc38889e905820e2c62e43f3863202144ee8677045205a429289f10e8610c415b8027053a03e21f1c25514210c664fc808513ba19dc294846313d90c5626388e90bdd0c1e2bc898484ab1a0c2678c991eae009c5aa82b70df2007c0c4866f00be17d2114c085039e2772113c79d010a27743d1879f13f22834101cb550d7e1b345a7416982d227e410180850c222772101c16913f202144ee83a3098e39a425a8026820b03cc6fb851d18e612c41d1401d803a27e408289e1061e27940b4c08513ba1a0c04289dd0a4e0bcc4f84105803a0c52076c6f5063102de3e282b7125a24ac5b08b450f0e0e145de8fdb07ae06241ac86ef0eda02ec04ec6771739007604289dd003a2794187804513c1007600e89f1010a16dc4ee401d861602144ee85050a4a27b4022804f031e33344f0810f061e035c4f280ef013a00746078deb044e130c076401d813a02dc0f8810500e22d94264801d08a219c44eb410585623b2a04ec411081201c405b808d856207c4765408596f228240428313062227844f2808d13e21494293822913da27e404cc3f302d1025e6b28d3e811b2de450480850622279418989e1012e095441389f8810b01cc03a805300ee014402a808511fe027404c8b79141219740468105141a2c7c49987dd0436078c4f281d90f3e0c8410189f1014226344f0811d13d1080e0468b7914120414506879f00e601d4029807700a2015404288ff0cba2c7c4958b4504061e242c9859d07c5080e039807500a601dc0288055010a23fc04e809916f2282432e808d020a283458f89330fba086c101863d03c627940ec892b117e0e143c18e4d13e20c84292830713da037c28a84d90a4e27d463f89f888471f1442d420380e601d4029807700a2015404288ff16f2282432e808d020a28343cf8c410b26080c29383e39c4627e2101c07300ea014c03b805100aa021447f809d01322de4504865d011a04145068b1f12661f7410d81e313ca27c43cf88d918810416046805300ee015403a805100e604144f0874f1e9a2de4504808511fe1d4c4f4886113ca1b643a889f50cba0c5c0e981ab1b1e20e45a28b1b13a6076418083850f16164c2d1846883a70df474c410596f22824165808d00e601d4029807700a2015404288ff0cba082c3a8874f0ea627d47a689e9057621844f281051b1e3dcc0d586c70d310416046807300ea014c03b805100aa021447f8b791412197441d88390e922c6c26c88891a7a27c2046c08d08462832046cb7914120f8c4f08a1100e601d4029807700a2015404288ff0cba080c19089e5020a20ec04681d287c70cb4101cb7914122844101879d0f4a27e419ac18f04cf208c7ab888c842f0c5c10b888684072de45048a1100e601d4029807700a2015404288ff0cba080c39f830b06260c444f089e50f66095444389f9042f3d5c0c780ea84072844039807500a601dc0288055010a23fc5bc8a090cba027404c89330fba080c4f08267062227945cd877101e607644f882170a4a06ac7e389ec84cf080c4f089330fba2844039807500a601dc0288055010a23fc5bc8a090cba027404c821b03b2078c3b889e484072844039807500a601dc0288055010a23fc5bc8a090cba04740e9c75913d10416039807500a601dc0288055010a23fc04e8099061a3e32042c267141a014c02a807300ea01dc02882031e963234504865f010a06ac08281d313c20c4c19a8b6883a7099c5068203191a282404281ab03a61c5c4fc874d0f4628420e9c05300aa01cc03a807700a23d2c32f81d30622279404b898884cf014c02a807300ea01dc02882031e963234504865f010a)) (q (ReplayFast.packedGroup 6 0x356465c400b807a001c4e4822512562bac00d89b91ade3564005401b803601f44e0401b840204c44d4822512661f745bc89d1007e00ec4e2865f04360a8c00d819b039627545bc89d1000e27243cf8dc313b1006e0e589d516f2274400389c9003619ac3758cc28337089449987dd026226a410689ad125a2d840e589d5007a066c6d44225851a26a411289c10263001c4e482b70f8a133c0138bfd031204c4179c36f0bed0896112828d851a2de44e8865f04022712146cb7913a2072c4ea800713922c7c39f89d90f3a1e944e0866b099e1bcc2df843a84b72de44e8831313522de44e8830f0b6e26c2113cbe9003d072e01e80071392072c68886c70395080601e80071ca227220e5c2011352072c4e082038f7a080a100c9c516f2274432f803d0ea626cc3a789cd0bfa08044d68313057606dc1068c4d107508060e587171381072e01e8b7913a2072c0b489a906260c444d68fc91361072e0e589ad0402247443487dd041a08960b489a8841b27145bc89d10cbe2dba100cb7913a2001c4e485271ab226e20e5c37d1d1600f20b4c007139201f403c89b880fb2de431d403d800e272401e89a9136a2de44e880791f0d00f64da8b7913a2001c4e4803d0cbe27142948525138210f44dc407b856a32aa020c8451b023c3a01ec9b516f227447c38b7913a2001c4e4803d062235644d8403d800e27244da8b7913a200f439f85290f3a10c433589c1031e133c3fe888d10c610dc69f8dc1123d00f601f803b125a24cc3ee8219035600f44d88041135a2dbc00389c9132226cc0028d6313a9010601e89b1007600fc49987dd043206ac4968b61000e272418b81d313aa010410089bc808301044ec8b7913a21e7c4da8af7102500f601d803f12661f7410d82a312562bac02089d9136a2de44e8803d197a30e417d89b3135a0e141b6852913820cb44b94041808226e40038bdb139101e633880638862284a020c9b516f214944e840098f6a085a003cb7913a2002400389b9007e010403e89d90eaa27343018063035a26c403c89a9066e0adc03d886911f2191c32186d70cae19646c5872b19c2271436384c51d063e1203dc9b1007e00f417c82c102d101e603d803f007601e401e865d07fe23f4420886b0436086412d82a7109e220c17d82f905820e5a0d6c321074e34d2031c007137206b44d48311062626c403189ac835b001c4dc8009035a26c41878045135906b607981ad110d07262e38f14835b0cec4b1407d80fa26c40d689c103920c3c18889ad008a26a20e4c7a3007e010459389c50a522c544da41ad80fa26c40048635007e00f402084cf035a195c32e86591352271402781c9044a0bec4348c5911f2254458689cd0d7a1d3c391820d13a907264d8830b061e3ce44d641ad801200fc01e81c910d224cc65e89b3035a0c2c1878311135a26a41b68be0835b00f401f8cbd13662c7c0d641c9801200fc01d80410fba23e45868b950c8a27344e286d70d7a1ca439182a30cee26a4188821a835b1d4c4ea407d800e26e401f807d035a27043d18529136a31cc56d84150b2610a456b8d93135a386402684631366195c3ae8c95139906b600389b901e600245ec81ad003e061c2dd8b58835b001c4dc80f317b200241d18139855e306203ec9c5000e26e403e80e58616021656d842d074634d203ec041007e19645ca88f9126600245938b1f0f4627544e084cf031e0c847d14009801226b43e089d10f8a27042948d6f1369002600487b313b100263e089d1000e26e4004830b061e0c4c4d889a9131a26cc3dd89d5000a23d43e289c100fa195c179407d8f82274401f80410a522e544da89c500ef19f423140098f3a00fc02087c50f7627044ea8077125a24cc09c88f9001226ca03bc041007e1f044e8879d164e271439f85290cae118c4da4009961a1d744e64007800e276400487ad001201dc3a0400b923a26b2004c00713b2089c04289bd09b200f402089d10cb2271403e800b0d96002428a85270a4a164c4e08c511369002611389d10cb2271400389d90cba26a400489d500161b2446080e5135a00140b4c759136503960e583311af501f63d881688017089c32c89c50cba26a403b8525136a18cc20a81c90a4e27044ca8e368013001c3a689d8800f089c04289bd09b200fc01e80410b46145446288f9161a273400389d10cb2271435e8c6d01c9001e020803f010a26f426c803d0b46145446288f9161a23044598b6100fa002c004800712c206b44e08c6713aa1e842a8853b0a7a0a34660876f0d6a1acc0978dcc851b02144de84d9007a01042d18515118a23e40d689c118ce275401f8b0d118222cc5b08961063106b6020803f010a26f426c803d0b46145446288f9051a06b4323428d808200fc04289bd09b200f42d18515118a23e458689cd044e01dc36b828d138a196c34089a8851b1efc35e86731a4a1d7414641ad808200fc04289bd09b200f42d1851511862544464886b044e01dc28287310bf618dc4e281ad0f3a372c4d88bc705f1089e1138b7913a10c6600e87a10aa233043b7853b0a7a0994237812f1a51089e0728227067a27043d187a50632276219ec227010a26f426c803f007a010419e89d90b461e7c28a89d5118a1d3c47c8b0d13990cf6113879d0477063c44684cf1a7e3d5c5d98deb04530ea47cd4227810a) (q (ReplayFast.packedGroup 6 0x8601f8d6f03f2002c2828075007a01141968025038a06940d180211bda081c07d841b085a083439b8e95017217441cf817306ad03ee70385930e6e083474a873f12562d1428e87371d2a03ec07e8225141d08366f88962840f10c428e8ef70caa03c43c985d080db1cbc6138fb2804306940e2803f119a0804036800b03f200fc2828075007a011439b8e950a362bfc28c8021083610c421680b9003e0e741ab4201841a00fc28e8227007e002c100820701e2174464380fd1bd9089e1068519007d083601f800b0402081c0fc8075007a0114196841b086210a4216820d044e062c038851b01f63adc0e182ee844f1cdc74a8505065a095c6bf80b90a3603c400f839d055e0f52106c32d0ba2145c0c2817902120f5406a8fd8840f0cb44668963075208340c580710552081a106c96307520cb43d983d8840300fc12d818b030a01c4100820d0a3210b4113420d831601c4196896305520ea4103c78f07ad08060fc87371d2a0614005803f0a0a01d401e8045065a19ac33a82b5040e0f5c10685d1003e08041ce8243883602e2106c42d0402083413a8f02840f0ad433a866b007a00fc6b7865703f21cdc74a873f12562d1449988f9125a002c0c2818b00ea01141968713078a1c3410382010b261744256820d04d61a9473b824504863622122c2c1135e126445a420d841a0bba121c35700421472103c70d0cea19ac282841b085a02e400f82450486081c150425b807e0cb412d8429085a110412b810d021e03c406a801f00e20aa40e183d507be1c4c14b425b83f200fc196873704b61e7474a85191046258a12dc657007e35bc01e873f12562d1428c832d0b2608944b183a90f1e0f62112cb7f070a1e2474040339f9a1e22005c7371ef20cb400582251c4200fc0fc87370eae3a540198ee104ce007c3af8d6f0a0a01d401e804513960abc1ea8385051a1d6c6c0851d1c0e096c06f873f0586308a146ce2500e1099e2e0851884b71cdc74a8e070e7e24ac5758b45126623e44968b611b1202bc2258b4d199500ce3ab803f0a0a01d401e8045065a1cdc20d8431085200cc12b8d7f0ebe02e2112c00b03f21cdc3ab8e950449095e0658eb7021108963af803f1396132c39b8f790eae00fc2828075007a011419682250212095c223841b085238b405c425789961cdc7bc8757007a011419683f90912104c3ad8e071cee0ba439f82eb079e24b449581ab0dae2df45a2861d1d9d089626587371ef21d5c28288450172106c227810381fa147205cc01d000e381c39f892d126624ac47c8b4515d6173c05c82c115ca26bc1c580af02c612840068cf48173299c5328bf9143102be00e800710e60b0457289af071618346a68163094233d404180b1015e212c45a8cb506aa095c6d9400b83f21cdc3ab8e95007e01d401e8045065a062c0c28f790ebe089420d8431085210b400f82af0172040c0658d7f1c0e1cfc499892b11f22d142e7825b09963924244875b0e4e002c6c4425b9c4201c40e182e681730cb41df8185007e10b400f82af08621cdc7bc875f031635bc01e8045065a132c05c85930a360404724847d165502e6174875707a21cb46708bad0dae381c62080b8844b3de411284cb089e040428e4225865a3884174820d81f61472100c51f01f60ba20fcc75106fa00fc6b7832d0e9a1eec7d882e91e1e1b34265877d090e07e445583bb196606d20fcc185020603ec224851b085a17420cdc0cb05d104fe09f8a2a807f0cb401f8d6f01322b3a09fc7a51441025e39b88ad15a100fe01f807d8e6e35bc565403f8f8a1c5c09f84c910b6122c2bc854b031e39842fb806f012e01d401e832d00fa00fc1ac8761108a066c32b8ead19aa1e7c38c419b865a164c38b8045079e111c36b86eb13ae381c012850d18821e7c756407d865a01f438b813f0992063c2fb859310b6122c2bc803d06da0f641cf801f096a04a439186570eba07e42928a7f150229e40cd8a7a83f32a445478a891516066e3cf8d4a827f38847458097031e34fc2a38f0e812f025c7114131869a0d540978dc6812f0cb42d885b5003e01f60c784cf0b0e34fa03ac03d065a01f452c8097033604fc0fc871906b23a2c03a82010b5e30f203aca4d0402007409f807d14b20cb404b819b007a07e438c83591d162924269873f12562d1449688b316c225d41658593026214ec29e8a5b00ea0f4a100ce23027d07e609f81cb8a96303a09fc07d0396152c6d4813e839701f452c803d065a025c0cd871906b2072a0cdc045142e195c32f819a83973a2c184409794b2025c783407d86fa3a2c52485290e2e293a01ecd6f007a0c4403e830883370104528407d807a0c44196818f00fa05a606c83f482631ed4196818f1eae16e41d48a4b07b238842648cfb0af210ca04cc7b50669025e0c7879d0f3e099c52d407d9a7e00ec61e403f831e1f1469f8e690b0e0f6401d8f570b2205e42ea403d808a35bc50d85291442063c69f8045065a35bc50d8525143a14a4510803b899e39a42c38fee80371ef404b400b8dae2b92003c00b06162de44e880071392006c4dc85271382063c01d89ad06260c3c4d489b10ce2088c0fc887d01fd00ee5bc89d1003626e429389c1001600f406c804513520c4404c89b08037002c01e801b1382096c6b789ac803700f40058b7913a2001c4e48d6f02d2) (ReplayFast.packedGroup 6 0x2b2c0a5808d00e21044241868308a102360278683011a12fc023408d8016149c39b86831e822a84027816704ea06ac0e781a303b20ac4565807d12ca2a8c2fd865902e239fc2f081c307f2102427c861d011a042c4738a4f1e5a070406f8efa83872a8c55088f308362e5447a8b7d16321d6c1f541718e9a1d3c3dd828f1fcd059e34182b30461054616f87531bbd052e06b814b044502f63ae8a6280171cdc5658151017a002c4b241078eba297a05ec22f14960ae41878b15150e02f450e865f036e041c5478c750e9e361a083ca4b045e0c3c58a80bd143a2a1c04b892d16fa197c08e853102e2297a05ec1c3017a02fc13640bd8d060fe4525830f162a2a1c11780bd15120fb432c873f125a2df430e81ab04da13f416c854b020e07647bd82b3195a1c645474107861e196439f892b15d624cc47c82b90c862d0c17a8c3919d6127c0b085c31022087a05ec4fd082202f410c8070817b19c402780bd066e08b205ec40903ee07cc338804f097e007c64b810702ce02f2136ca4b04da2a24341804f081210441928071085613f432080cc88571044525830f045e0c94038826d15121a0c21586cf097112fe2178fe88973011c2628d608857152c15c8a8f0bc210141af868484db2c543418411150e1964117826d00e20c9606b84fd0433052c19b82228387292c15c830f162a2a1c27f80bf0432013c27d8995038623cc228848300e208bc1368659151210ac3208d9284db0acc18782b90e7e24b45c082df035627fa117ca850e6e3e443d1874d152108665428737143a197c0db82df170224b439f826d1f21070e27f80bf14960ae41878b15150e195c341866b143a2a241f681e3036e3f146348b1d1076219447a8c1304322bec61c8c630056058424f863282a31cdc565822f02a2259458a8a1d150a070c136c74d0ea62a447138a5e83872a1c32f8313151e3c4408e873f14be24b45be8f2902e31d7454541519b520c6c41f80d919c605c449c84ff02a2070c2088070845f1a0c117408d864a042c0468c48845f08bc39b8acb049304340fa422f8e6e2b2c06b89310c7d07d60278325045e007c0fa822d00e21044228848309f50436027832501de0614086422f809e0c9425f80710492102411681f1189212e2116c22d04da08ba25fc411097e114231fc325044518f62928a8286471a0c191463b9d5e131c26689eb003d18de3d08c548897196c696844a8c671fa410f44ab89561e1a317cae50c4518a63ae8a988c47087c41981e8830f061c64b810685ff198c17f4615969e30aa308ce9308c9181611b823508d117b602e88928bcb05e461242a5841a0a922f0c06f0cd1174e11c83c4864f0c9c74d45c781b63a5c03845b797aa2ff463b801e8b67035c0a941b383660d940d745ad827609aa2cecabf147e0c3c52a45959c0e2d8a2b4c0bb0ed5151e5638ab516862af229acac518522ac228fc7b3074e1e6a28ec06d1149145e35886af027d14365538a8d1cea16543ab8a9a89df343c23444c98a8614fc17d8553034912ee65c8a291d52295a177c1c515d909a6398892b15d60c4413482ef19d6087a256cfc510c9128666d8a7887db0fb454443d391a2250c4a8853d0a7626bc1e94499844e04fa244c20d027d007600e85e488fb0074694447b803a33ba003c007003a16b2237c007003a174a234c01d000e3832225c0071f851126003801d1109110600e80070ccd0886003801d04410fee00e800707f510f600e89aa806f00740038036833f001c00e819e84d3001c00e82688877001c00e8d0c87a700741e94433803a001c7d343ff803a12ea1fbc01d1f290fd60038c2e87e700746af43e3800e1c7a1e8c00713cd0e6600e800707310f3e00e8007182d0e1e00e8007070d0f16003801d1a110efe0038d18872f001c00e887e84bb0074003825c86d300741b4433d803a2c0219ac007003a2f9a198c007003a32fa18cc007003a33f217dc0071a0d02a6003801d01510bbe0038bd285cb001c00e881e8587001c6d042a9800e359a150c007003a347a14bc007003a2532146c01d000e3452135c01d0ad1026e003809a84cf001c00e8cf48027001c009425b800e1f2a12bc01d000e34aa122c007003a34ba121c0070f9d089e00387c6844b001c00e8ade843f001c00e87fe841b007400387fa840f001c00e87d68403001c00e87f48107001c00e808283f300743ea41d1803a1fda02ec01d00b9069600e87f283370074579413f803a1fba081c01d124d0406003801d182903f65d68dda81f728a45588ab91e662afa03ac66b043d01b67688a6a80ab3b3455e403f8d06111a01ecac714d62ae45588a570bf633b201dc32d007e002c010c18f007634fa005c0211c420cb4022803d00ea00fc6b781f900160db4422835913960b94703806d0e7e24b45b0876f00aa2a7453f8abb15660b0407e406d8e6e3a5476087551d8a0b047c08bfb027e078c70384cb05ca01b428e851b0836258c5ca8eb911ea1a9c5be8b611f3a1dcc30c84e714fd01b676282c10e6e3a547608755027e078c70384cb01be03c417c886510d23e7447c806d08362be4155896301f63ae40808489089103f62698cd281f7141439b801f01f602e428c8e95048503ee00f85d101731ecc4114021865a0b9c100806f007e0114196802103a2104c0cd842907ee11ec224810305d1)))) (q (q (ReplayFast.packedGroup 6 0x1d5c55a422b97fa383a0f9c04f04563df40f9801f019a061a0b5c2b707ae2eec6c5816b17f905f62fd8b9502fa188a116cdc5080900de29e853b0156116422a803681ab1d5c54d8aa7132e0e1475183a1074e123c535806d0e9a1d545628abf193a0eac06a8359045a2ac46b48773127a251c438888b069e0d3408a8117023208d411b8239041a08942348245027e0fec29d85df103908b61d5874d0eaa2afc06a841507660d643ab8ac5193a2a9c3ca83a1074e01b45358ea3070a2a6c3ce82ab132e08b453e42ab907e0aac79b8383094a0fbe5d688ca87571d5455f879507560ea43018d411c1e2ae206ac7951d4603541f78ab881ab1d34562842d0ece1d546b483851d46123c1d08a6b074e295c03680d50eae327455f8a9b154e265c1168c6d14f908b6269822c885b0e9c52b87570e9a2b1464e8755157e1e5c54d83a114d601b4751848f070a10ac7458acb085a2be206ac6350eae1d345628c9d0eaa2afc54d86a70856120c19682e905ce03540d588a5175a239c02280fa89071d5c54d8c9d0856134c7458a7c88df14e4350442b932e29041af8773128624f4453887109be13841a78e8f022e08e423744158eae2a6c54684d9074e14341da83a100da29ac751879d0df210545a786cd098110561ac8a9b070a265c5628c9d0813229c12b422d914e134c2ee8256801f25ac53e4001801e000411643ed831e0c6c1b6839b0f8a0f621f5c7b1055e1c2c0b743e1831e0ea41d5801f098e3d5c64843bd856a312a1d7c2b912950c162678eb91eae31442fb82b503123c5a17ac4550aaa14ea171c33712110b6618b84cd098e0e8c7ed42b1899e34fc152c3bd1955052e0c7857b060e387c0a5428f87aa1c6c1ec427d8f8a19dc15b8f531b1509b65128afd144d091e27b82d30ee5008e0118eb6845f18cc015422d8bda100a10cc599168a222c3c488d5014614f40ae84488387070c2f142058eba02ea0f8c75d0ad1070e24982a483830efc30e41a98bf6313c631415189620c140bc808882171d7453640d7857212b457d40a78346081204bc0711c42053c174407d8186031424c4053819a3adc085400b8e6e01f44b2808d0626002c2938acb00a6102406b8c6d154206dc04b84ff017e029c4788b5102a1029e046873700fa259400585271596035c6368aa1036e197c02983e1130e2b340d48731134a029a0d4c00b0a4e1cdc03e8965011a014c56580d718da2a84204809709fe02fc27d81b706260b7c42c81a91a85029e39882bd057e18740098e90812f023439b807d12ca002c2938acb01ae31b455081b70cbe0c4c4c38acd1cfe029c0f88097125a24cc5be8b6117021f7459a8969017a0d9c171876e817b07440cd80bc814f2a844c38737154a02ec05340d78e6e2b2c0298409132a1a9c046873700fa25940058527130e2b345d68caf16f62a845528e7f014f17f40bf82190386377a029c08d0e6e01f44b2800b0a4e261c5668acb014e014c1168e7f0382035c5d68caf1542086455240d7845a122c353854b062601ac06b822f14c60d7c3b9894310ba0b6c4a081ab15421054573422f97961d7436a41c18e6e2b2c0538053045a152c03e800b0a4e377c0e084151ccd08b62c28b7a80a7029c2a5873700fa002c2938acb00a6377c63687530383023439b807d12ca002c2938aa1036e197c18989871cfe070c38c8b63012e0d9c1b286b3126607440cd87dd017b21543f3827c80a7029c046873700fa25940058527130e2b3456581c1017a2a940298e7f043231b455042198bfa14c447388f1114a2d4426e821880a715d454984d909fe0fe420a8aa10cbe06dc2fe8052817b1d3c046873700fa25940058527159602f473f4219836e197c18982df05b604dc1b280c7100e20341df88530fd607e401586b3043a2e3430d40bd862631b45508219128202f210cc737170224b410c88ac8383029c39b807d12ca0234189800b0a4e2b2c05f80d71eee2a840db822305be217c42c88ed045e06a6046865f0e6e01f44b2800b0a4e2b2c79485fd1cfe15d40d440a78e6e01f400585271596070406680a7045a377c3a981c2845b023439b807d12ca002c2938acb0382035c0668f77154206dc0538739017e0c4c16f885f11da08b4117c219154908b6046873700fa25940db8acb0bfa1d1430e40a78e6e2b2c06b80bf011a01f44b2800b0a4e029c52782b904463ddc5504223862606dc45e88ac814f1cdc03e8965011a0c4c00585270416088c551865d0e7e24b405f822d0eae2a4c26c822f1bbe298c3a48b0706be029c552422f8eb208b639b807d12ca0234189800b0a4e082c1118aa30cba1cfc4958b45126623e4689805714c608b41c280ff03b2274c2e6422d93421732111c1ff01fe380c4f983af113d08663a781f18eaa3a520e1c7591d29070639b84fd159506a645284d9152505c634184cb08a1029e3a78e7e811b002c29387371596288404680a709f5059e36b8b968297246403840a78e6e2b2c053841100e2035c00585271442023427e40a78e6e2b2c005852714420234569804f00fa25940a58e7f09fa13ec1fc8409019a06f4053875b0eba1d541238a631a263a5465481a9000a07c44a78ec2814f2a845108aa5017617f40b88167014d05c60ec81f303e22a8c52786591bfe0ae4187851282cf1a0c510414b9c3e023619b8737009e) (ReplayFast.packedGroup 6 0x8b61db8a37016e2a4c5bc8a9b0622065c1d58a61057600141af8529125a29cc1e083fb0cb2152c1168a9487572de405b819715360edc51b8a9313060f345398759153e0eac1fd892d126624ac5b088f9168a33c4051840d152a2cd42208ce907d510361e68a7307562b4a1fdcb79016e065c54d83c10cb22b4c54a43ab8a961d641e68a73076e28dc1d583eb949a02dc5bc8a9b1322002a1d5ca9f16f202dc0cb8a9307d633a44a88b7307550fae1d58b79016e065c54d8a93130624b4499892b16c223e45a28cf10ed61dbc05186a706ca31b42208a94879b2de405b84b887970e446dc43b796f22a6c05b83b700150f0e1cb8ae4876f144c1db43c196f22a6c188873e876f29341db8c730962141a1dbcadb14990ece0828a1e87570c445bc8a9b163e195c1fd43a1816e2de40058a9a873b1d3c54e437f816e2de454d8ae300150dd618e8d76865319645b142938ea6298210bcb791536197c32c8a1f1c622a5a076cb7915362a745b68b1e816f03b43e280b70e120a6454e82930a9617bc0768593042e2a7c37d8f56842f03b405b8299153a0a4c2a583110f8a1b5c5bc8a9b0f3e121410b8c4085331c2438587c50d9a2dec5a785811b7d0a4e07680b70e161f145bc8a9b05261e7c54f86fb0df23d5c00f832900be19ba149c31101da02dc384870b0d4e1f145bc8a9b16c6085c2fc8fa50bee017c57a4217816e03b45bc8a9b031a06245d68bfd098102de3e2888d16f22a6c5aa8a1f016e197454b865f152a195c71c8492816f085c54e8b79153602dc51b8b55143e0c4c26780ed0dae388c5d98593153e1e7c6204217899e1f1442d8b7915361f14076857b195629cc1bf82b50a4a2a0c0c78e23042e0f6a148c179076109f64c2861484571f1467b8614813b0adc04e4217853e3fba0fac2b91a9903b610b87c501da071e26786750e45060e32e8e010c061e7c12f8c9f13422bf40b2844881db03b40fa821704fa287c5bc8a9b030619742568a9714e6368c31e418396f22a6c0c18a9d01da1f140fa8217175a06341ed83eb153e1e7c38e86a70622071c5b14217952a085c0c18a9d016e28dc0138a1f045624b45be80051e5218a4530422b83ea060c54e87c501da02dc51b8b791536075c54f8a0702dd085e5bc8a9b0cbe009c50f41f5899e07d402f842283eb0d640c18a9d06221f140768b7915361c8c3948657079a0abc0b78a9f0f3e1c640e3c54b0bf1060e07681830f8a085c0e381f50bd21c741ed41c7842e1f1415281c70ef9085e3e28b4f0afe133436687cd0e51060e3e28183169e15fc26686cd0bea0f3439441838f8a060c0fa8b7b0e3a337a0fac4cd0f8a355c30a8721137d060e3e282a50efa38745bd40ed816e07d426787c516f22a6c1f08a9f042e2a743cf80ed070a3abc39586a70cae2d8c58f854b12562d143c485930305085e07687bd099e3abc15281c79ea22dea07ac39d198903b626783c1076a0a441e18385016e28dc5bc8a9b056e287c07685931eae2a7c07a839b14c2071c54a8217153a1e7c0028298842f0a946ae41c796f22a6c05b8a37038e2a7415285f881eb03b41488f5702f23fbc2ea8a83153e164c15b8a1f070a02dc51b8b791536164407a8a95038e1d4c54e41c78f3e2db40eb40f5953e2de454d8753153a1e7c3c48b47082903b61e083c30bed02de5bc8a9b038e02dc3cf8a9f0f8a085c1d540b78f8a071c1888b79153602dc54f8217149a03b450f80f5152e19740f1873f125a24cc4958b6111f22bac11582931eae1bec15783ca85271e6c76986d71d3a2a62115c3850742328453040f58f8a02dc54f86f30b7e03d411582af1eae110c0b7422b816e2a7c2df80f50de61f14335872a81eb1f1426384cd003e38845f483a9055e3b7a076c7c5016e095454f40b78f8a071c1888b791536144c52682d901da2c7c496892b16c22d1407a82b7016e3abc39583b70cda10345778a97070a06344d08caf153103d628980f5149903b616c83170f8a2de454d865701da287c32e865f152e2a54422829304560e947ed40ed96f22a6c15b837501da2a5c4cf83b28a270bc41d544c1952a196454b44ad96f22a6c32e865f152e394454a440d856e0cac1eb40b7865602da1e5c0c1076f0d64710876d099a1a9c75743798d66066a1bac6570f8a338471080c0838f1c5c54e40f581ea29cc5bc8a9b0a5212b454940f5862e071c41f80f4838f0c5c67183791bd6388406c81c6862307d418884c102d229ca074c3cb0af20b643e289850bde0dd41db8dd3081a03a21bac3cb056e0f5c1d183751e05130618881f5095b2de454d8525085a2a0a05bc6d7016d0c460fa8b7915362a4c2568a1f062229342608d6d01eb2de454d80d91f8e03d40d180a1001513065bc8a9b152607d41858529107e29ca256c04503e90c962fd825f088107d65bc8a9b146e0c4c1878a1f095a2934086c325021a07d2124c325049107d634181f485af186c16b876c895b2de454d830f149a0c4c50f8a73095a03cc19d84c109f33fbc63944c196f212e654d8529152512b65398b790c7a2a6a252c2b71e8910565bc8a9b143e12941858313146e20fc20a44a596f22a6c292873f14e619747288a9689272a0c5bc8a9b0a4a31b4539448382de002a216c9a7007510562928a7287f719642318a948767196454a43ab96f200ec54d42ab952a)) (q (ReplayFast.packedGroup 6 0x32b415a84230ea6066434285070bfa130c24284d90996124c290c06d18b5132e1d18d8c8987130c264865b0c2231cc24944c380a227bc0e7436f8c1e3f8422a86850f7609cc35384c30efa32b415a8f0306de163a261c60f1fc2115425ec653169d118e3a9819887431a8c29d823909be0e8221cc6df0dc21a2c29f82c5822e045424442938d1a0a4c1cb42738c1e1d347f0423b916608ec22c853a847722cc45a8821058e0f120b7c7b102dd04e62be8f76816722cc0ea8749058a02bc059406780ce28e4221823b0872019c2218463147604e439f88ad0a26196450a8079147904e623187b302720c2c25d82b7009e1a0c5f889ff1baa35c413983d688c719d40338a39088614a42318a32887304e40338a3908860dfc4968b6108721d543ac874d17c6290c1fd87a5198215a43538755147e0dfc5ed8c6d147a25ac51944839472110c29485e08873019c289423b8f4a1f2209cc067035a144a07bc3a717d2147c00f86d701ee2f347cf852080cf019c49f87b500ce0e9c2418139003d019e03382551429019e221823b0752019c3da865d147a133c0398f57196d0ea67e884ba84770ea47ab8d710986179a033c255142a110c51787b500ce28d4292823b146508a61148f5680cf1d5451f87590b72146c518851901be106c0338a3d196e10e46b8406783c6019c25e4483874e1ecc22180950df20724241442f890a124c0cc85cb09b230ea203c33707be053408442b385763cea0f9c4070996111a0dec1ff1fad061e021842f009e133c72e82b303e609d40de8727019a061c5fe429b81420a6c5f6419f8e62067a186c30d1b3d000e15e800281671ccc059416b8cda05aa2eac5851d41174633280408a5b14b42ea458d8a5a16322c7c52d0ba11626296858e824714b42c44029824600a22b9c573005115de2bb8028823f047c0144125824a00a222fc45f005116d62da80288b6316c401445af8b5e00a22b8c571005115be2b780288adb15b4014456b8ad600a22e0c5c100511a163a8802889db1d6c0144037805a00da0d4c65b035110f63cf84ec8007000c21e41478e26051a0fac30f03e905ae195816a81d30cac07441118f8a04421dcc3b9191d1a061908ca68cff3d8c24545cf8bda173a191c677162d0bd626982f480fb00b403e431b86360c8a338c7bd1ac9011e3388046887700c421d467d9d6a122a25fc66b097d19ce3d9888684ab1ecc12a466f862e3c82094c6f5025119a602f8fca8ccf19f47a0465580de3d3a329c58316e9194661e84928c971b147cc46499cfe122a322cf810829106620c81988c833c1c249463f9d8a066231ecec1084518ce78884848c5f39c420a46299e3a11520a0c141032d18166bc848a8bdb30440cb4015802a13222f4cbfd1a0115262a480288bc331b451945df8a4a28ca180c301062e0c7c02b4039935e00e44a745dd96f220a206acb7901a910ae5bc842a801f2de4007459d96f2167225dcb790975151e5bc85468a1b2de4286453596f214d228ecb790a3901b65bc806c803b2de400e403d96f200f207dcb7901f5172e5bc8d40806b2de401a45c996f2360a2e1cb791d4516165bc8e948aff2de46e8457596f238522aacb791c85153e5bc8d128a732de473e40d196f2034223ccb7908f1144e5bc89648a0f2de45fa44c996f228a2260cb79154d12e65bc8996895b2de455f449396f2295a245cb79158912165bc8a8c88ab2de453e444396f22902211cb79157110565bc8ab0881b2de456540b38a7615040af80b287f7290c2a88a3887d7079466e8b27093e1ba21e6c6831ee10f065bc875700522a3426c850d158a327429d43b79cee3dfc49689050d3a289c557817f147d0ece5bc8e4e87571bec00f43a1878a0d421cec31911cd0dfe3ab802886a313242a7853e86231a74302869a8527045c1a8400792a2001c49142679c6608b63af8028842f203c2e141f7891611fc35240c7818e0b820cccb7914d5065e5bc8ac6815f116422a8498802307a40cc8011183d00365b882c1015e00341334131847a04c20b6c013104903b615f8242805308b454b802906fd02062d080810f0902de0db827e80532de405b8a9b005203b454f85c9001503b605b877f0b9600a40bb822d16662a5a014c59316f202dc1168a9715360e840fb8a9f0ba2123c10b8a950052197c03c8a1e805308b454b8b79016e05b454e819706222a6c1db8a371526260c1e080ed188224b4495828b16fa2d840028b45166a18dc6788a6103a2066c48b822519d229340148a1f1e521b9a10bc0b703ee174425a83a1045a2a5c21c8f8e83ef08b454b83a112c61c045c3822d152e0e844b1870116f202dc0b68a9d032e0edc51b8a9b152a328c002835f125a1f841e08a1f03ee085a0b6c3cd045a2a5c1ce874d076e02dc3dd816d0ba20a4c15b866d11d105b63dd839d02f205b43c8874d076e02dc149c05705250e76116837f152d08b61168a9d0ea60eac54c822d07390eae5bc8a9b016e0fac00583b7146e298415d8b7915360eac54a85fb0cb208b454e80b715260f341fd8933125623e45a283b318ea06dc0d88dfb0db2274c77c8ce7014618ba1d9c3b7146e2de41d98a9a87f72de454d83b7146e1cfc1d9c30f06260ecc52643eb96f22a6c05b8d6d15250f3605b8a9316f22a6c3d18dfa87572de454d80b7152635b41168ba51539) (q (ReplayFast.packedGroup 6 0x22ec62c8d851166075427b82f704b60bd42858216852712e4572836f0f52241c1498958818721d443b8873117609344a784f701860dba12cc6a704a6099412c8cab069a08ac4398593187d0dde3a681970dae17743318d5686df12e45728d390f521824305822712b10d0e346823715ca08344ac87a88677134c1b78559022a0ba443a88d106aa1a4c2a042ef8c1601f2174c4d31b0a229c30586910d1e0f147b242939b0a0a4c453429790ea25441a7834d022e04543468237027e1e2c2d2820c8527182c113427387f22cb2108c7c5056a0abc6f580711eae06342f940cf8f8a384a048c0410d4e02447f0857b09f6104430a40918272010606781970e9a033c0cb82730f6612b4048829304221054353867500820adc6c588670df63fd2020c4150cea122c1bf845509a6108c30186a7008210342218759035a066425d851d0c5a0d7c42c8cd68083105433a804084c721146c08e5a84270dfc2a684d30b26258c410853b1a1e09ec08b8468842302441088414819f024420a80cf042309cc0f9c7f10819064619b8c7a819f1a9c0488415052609cc0678191045a06643538091082a0a4c13980cf032212b421186030bba1dfc22a84c103e61a14245855f133e110c2aa8d0b06be251426b84d518fa378c12685a10b3e0e34103801d11463cd20f9c6850b09064625684230c0617743bf84550982134c2cc8d1d188e1e742c282b70cee1d4c7f381990716124c0c8833a819f033c0cc877f03e61d4c2c241f3819e0664256842304e6115414981f3132212142868efc83e7024420a80cf0332108c26481b509260a4c06583910726078c1398455095a130425c81f308861d4c245855f042203141b3840484231abc358851707ee074410687e910aa167c051802b054e34744a88297107a084a0f9c32d033202441a18414836b0c2c1a184ba81971324211849303c6177425689a118ba254418584bb18a60db464f8b0d05de0ddc1748657083607cc06540cf899212b421186030bba09cc22a8293098212e40da80cf09260e2c0f18685091614e42af88e51bc62b947728c5d06c6255c1088517041e0aa2067c4ad09820a4c13984550846177426481b50d0a033a0dac6030972134c2cc854d114e1cd462381b511a20e3c1c6826304b2208429d811908b2115c08187f90039033e3bf8091082a1a9c2ba83170cea18ac209840b1c42033c19344958716326a236c991092511863a9848a88730aec1d0c75903310dbe02e86ba8527024420a86a704e60a4c0cc806d0576110c24a834b864210345f680a10cea17446bf897685270a4c24982b90886024420a832d068721141bb429384e62644206427381222f9420a41938cae198c0c94251862e30d471a83268123183c7f0809108c5064e64f842282d731cc20640918c1e3f8428386a7095a1aac356860f1fc209cc048819304a1048e3dd837d03a62624342816b0efa053c091806f1bb20282128c1970d5a17f426082510d160a4c45388d10d0a153429d429389a61a12128c4c1097206d4342420f8472083a11dc5fd047206c4107c1e50ff106d6269854d114e311c468838d071e13bc29d4193867e183c27284ad032e17f425c873300da0aec22181930bba1eec1be8d91062e074c3be85070d0a152c0a78123047601bc4a7878b070a31140348dd8832303cc0c841938c1e0cfc03682bb0886139426087bb06fa36440e9877d02d61a140a7812300de376405081918a461212048c2730c1e3f8425684550ea60664048819303220aec0da41918c1e11547f084ad04e602440c98191036b3a2c22141918c1e3f843dd86a7095a09cc04881930efa152c22a875303321a1428381970d5a1aac25c81b506ba04fc0c886df0d1a10e41cb828d11ae045c43d835483231eec3be85830ea606643428507095a065c2fe819113021184623419189721d4c0cc835d034a0b2c3dd877d195a0ad42a586850a0e12b40cb85fd041e064443b8873049a253c3518457051a1e2a107c68504720d0417d8c4683230664256819108ae2c2c485824d1162254c29f83430f15064625c81a5027e0664256860f051a0d5408c8117041a09ec128819105f602bc5858f5f0a7506d63dd86a70efa32b415a85830a961d4c0cc86850a0e065c35686ab0bfa130425c8293069613240db81b505b6217c42c824d10e2222c1d084570d26083a0dac30b07ae0e140da434b832e12e44c081b485271b7c34684390de2083a0c9c4550ea6066434285070f76065c35686ab098212e435383590ef60df422182bb06961b5c36f868d041e21e4458819300a21322107c353069a04541464193836e1a2c34686e10dbe0aec35686ab0bfa10e42a9819b027e0a341128293022e21d41a8885d06de2004107819286970d2c230c4d9139612121a5c1970d5a1aac25c834a86df1f6442e861d08da0b821a5c2bb0bfa06d47db88a7071a0e3c1a540918c1e3f8422a82730d4e0dbc25e8090869722c44838d0f08d21a8c1a58542836b1e2c623894f09be21cc1a785d3069902460cb85dd08461d4c0cc85070f7612b43be8cad056a06d404980911fce195c34184c90c221a0424941b58f761df465682b508461d4c0cc86850a0e17f4261809510ce195c0da8e8b18e60c84221848507ae0aec26c8460836b1d4c0cc8507092606d430883d7066e1322261c7bb0efa) (ReplayFast.packedGroup 6 0x183c088844304fa0ae45d686c90d7a122c15b818b05de167405a85390f3a384c02f867700fe17cc203862915b2057a0a1c6c70916110c08884bb04fa2eb40c5830b0c1e0ae40bd81410d921af415b82ef0b3a02d43ce879101ea0664002894f0a72384c02f83590972250c49e88710afe3a3c11c823702861e2c36f8697114e091403f85f30c5216bc0afc4d10909050e25d879d1c26017c063c5931bd102d609584b90d4e082c0a180f5033200141af87e31c3625244a78bc31286057c11a8239046e1e1c5b8885d041a089434b88071056229c0dd82c3016a031a0a1c18b056e1a9c1ea83dd1fa20d641b887070eda2f0c0cc893d0b2614344a48b45028608cc3c3801f1aa21772078c0f1198d05ee36381110b8612ec18582b70d921ecc7c24143830a1ddc0788277028605ea092c38105c5044635384bb06160adc33b86c7175a1b2435e8297024a0a7408884c0853b12ec15b827d06160c3c0888a38824b05042ce84bb0cee0adc04a827d0bae14e414e830f148604945ea80f8824b062c0a08095012609f41858a3505d2253c5b0876b0eda36f42a583590c5216cc1ea83b11c660492174cb8f17a20e145188e1107a90a762eb85390616110c24582b903160a7417782e90b822f5421185dd1342180c5e2894f1e3e152c00284530a9204940cc42ef870a0e2c1ea8e1103310ba62eb850d090a1e245e1894f06b20d7c5b0852303321dac22a81250a9616ca14ec5991e4e17742548bd509090a5e3d98bf084571ecc15b8d8b10ce0eaa0abc7c5169e0e041b98b7b1f6a13342c883bb1e9208aa04dc1570135008e641802284fb12ec18582170d06073c02782b70462068c13e4293839e1a0c15b829d01f21bd4023427d949e013c249800b0a522924253805284371a0c15b8095098a140c07c421789760ea471180430bca073a107c2cb062600520efc75914d9000600084f680df37e41f1406b80de01ac2c441b5845a06620c9c6630b6d047e3d8879a823715b42b8807080eb113c2598c1a808301d4711804080eb010403a86a702363f840c783210ce209f203dc7c5099e19d4422872d00f6185208dc67500ea1a9c02087c5013a0e8c49f801f055e181a04ec4c7096a1c8a03ec7c5013901d603a807d0459030e2da8c8481671f1425d8677056e219c07a8fd081231824177407d80ea1184048845509a601d419f8493008212b425c86a701761ac42ab80c3032e047c26487c5041e145c40a819300fa06340c489990846078c05988f5161a106c267872d088e0ad4763407d895a124c0488075067e115426980bb0d62155c0618197023e132410784b90a2e20540c980410d4e085c4cc815500fa22cc0da84850b4614f429d811b0d1e233a0dace41133101f641d8041095a124c0488075067e115426980bb0d62155c0618197023e132410784b90a2e20540c986a7042e26640aa863507ee231c3f487c50d52133c0da86610e5a0a8c01585d11c46086c221859303be0ae4234807d0a75085e2568493067e134c2ab81970992064c3e282931c223c344db81c6832712e43318193084602cc47a420f8186010404880bb0ec601d4353812b041e085c0388675052713343e2872d0e460abc71e801f096a39a210bc12b00de0ad42c4818f042d09ce2678c60842f1f147398c4b1fce18ec00f870f1e0617d2107c12b00821f1405d80750d4e198c4cc8189041e0ef4038420f908a02ea0adc6770f8a0adc0c48b9d1895047e05d867700ea01043e282b7173a3844067407d88aa155c35786b109a61a9c46888bb1b0a229c305807d04e5030e3ac807580821a9c03a84cf176501d625680c309161abc358806d0332024422a84930972065c1c580750aae0ba44a882970ece0d8c57289af16e2145c37085a7041901d60cb80c309163f8403681990122124c02084ad0d4e01d410786631332056c304860b0d121a443538663133216d40c4815507161abc35887c508aa12e4149821715ca21d43b288bb04e602fc03e84431b0218ac2408e2100e215c408f815284e7115413984f68527115425c86a712a2253c45d887306aa0d3409787690c56145c1fc8227015613da0adc155071612e439a88a710f6254410b868d02b5085e1c58355069a04bc3b383c30a2d083e03a81990926065c1c584ad00da010421185dd0c06056e7378c4680eb065c061848b1fc2010403681990122115424984ad0d4e1344242821700ea108c2ee829309a2135c397838b09721a9c318862b0356195c33b84c903c6064c772861111ea23f43b3887310d6083c65a82fd0586057c0ad4293832e16bc03a85dd084601b40cc8493095a0a4c32b86770c4e132424a830b09760b9c19dce21099a39a2149c5af0c5a063c3e2848100e20ad478c8725053e3f9a10bc0410122115426884850b5e1f140c685710be5030e020806d0332024422a8493095a030c20a85cb0d0a0a4c269821685270e2c12c4217914e254439a887b0d5a1aac3b185d70972085c1aa834d025e045c09f819b12b61ea43a683c3032d085e3b185d7042e09663a68196842f1a3410b40c38ec6010403681990122115424985d7095a12e4353860f0e9a1a140cb84d307160ddc0c782590676119c23b84750c2a19c4185832d0886030c3488217914e311c4a885a70b4a0d0a061c38b09a612e406183550232045c1498951129e))))) (q (q (q (ReplayFast.packedGroup 6 0x51e071800700d22a845108a4f147229d415c8d430247134c0db865f0bfa315a071c06901c6029c3a68753024611542838197098206641a5868509a615343a784ad008201a426484b903a606ac2e58147082a0e8c60584230bba196c1ce8b188247048c0054147862e074c1be87bb00d231141eb82b51bb1048e07180a703a601a409180a1127e064a091c0e3042e0c5c0e980690246051c1b7421781c601a405081d281c7038c5d28203810a10320b5c4230bba180c11b415182a229120abc4df09c2096c12280af04ea0d420a0c1411d01038e04280e282a328c43d180568283389c20c411182d62b6c079832102a234da071c00b0e9e110c20a85cb04b2130434280e308c614142cc874f008201a42648d59057612b421185dd0f56239c5a28b1b161e22943c587af01ba138426f838f042d038e2318685090a13643a780690992010424688e70f563fac211406981c601a436386771ac21eec15b8867063e0e8c1eb8c0d169d01a61018377001601a2071c7bb01c60442034c259040601a41bb800a80d31dfc3dd829b00d205040c781571c2505061bb840c80d30a6c22a874f0b9601a4722842280d30c7c1bb848509a21d3c25682b70f7618d436c81410a1a1a0c5cf8b4f00d20f7c1c2839b0746311c0cc886705762dec3a5844285371d3c2e58377090a1d4c342819909b2168c1c0849300da0e2c14d84230cda011400382310f6e10ba14dc63505350e063a981990e9e172c72280a708860aec14dc74f0bba0ddc24286850b4613643a98199056e1eec62389810d062e7a11dc659125a2df42c58937053608ec355849886ef1eec0718373820a04420a0c14109590d3e0c483a507b90a6e2fd82b9125a24cc49b8b7d170221cc4598905116a352447c823b1c0a037427086dd04b609141c3827506a20d3c1ae80ae8053103c01440a7865a0df467140a18536029c050434d89ba096a042c32101090b9634a869705ca0d6c1a6437189a633e21b7c1bd1b2d0d26784869c81cf203c11280e7075d0d0e26783cc84eb165c13a431398e2186a04fcae9013d0c4653a8a1b1e4629e432e827c8063197450d402f93961032016c031005a00bc6ce8970861f2a1c7928b22860f16c438142fd8dae071a177cde514750ba653d85fd14ed0b8e6fb83ad09f10b5e2da801e82670aec1ae813305b903b615e80ec853b0aec17d83c5108e395c0d241678836059a14bc9cb1545018603086208527063c183428f981e2f5c60c427d8b32310213dc74d158509d62cd8224842f1a1c020801d020608e410b88f4820712e410f810311321084323423f8e660d2429e423788aa134c3438041097221344538c47049a23441c7869d062215640804231892614840cc421b8b262f7210bc9051ea9049609284230cd6133c65586cf0f7220da0bdc1550621050621181258f721b643018125169e384c2648c0f099e32ac0a082b50d9e195c3964141829611540c7856f0ce2134c190832d0926317c2214125831e397a059c6650862349a046c56d0236388415a86c301a60f7a03fc5571605001e25d827d00fe0234221817b000e0dfc0a082170a1a02cc08887bb091600e40da40b38d0a14e2003c4bb011a01fc00381250915001e25d808d00fe08dc0cc80070286108c301875d0959001e04684bb00fe001c0a18422800f023411b819900fe05ec00380b303772c5420640078c6a0234221827d057205ec24284d9114e25444a18237097601fc10d81410ec60adc25c830b0c5e013c3418b5501f208c46ea84c10b0a09ec0d58253000e33c431b80a3037508de046817b090a12ec03f827d0886086c0a085a3000a253c1c589e30f16130411ac6d7004d086e15b87b31fbe1a0c11541eb87221b940f384aa837707440d2819b1096089411f8ce912a2253c45382fb03ca200a0abc1571fa10616793822c82f712ec046844300fe09f4185802102860a4c02884c10f3a1ecc3dd81410916057c02085dd1e4e06d40bac0051a9d057e3ae819913c613b2011c6830cce2c54038818b004505367f784371a35050e02380930435043e7f78e52811b043c10b84bb056e082c0468683039e033625389ff03463adc0668e62824b1eec088c29300a1043e314827d061e085c6d2407f89760c2c03f82b701c103d63ae819881e3063c1838edc81c70adc5bd87bb0249038602786831baa09d411840c781c6038400e40599132016428a408996fa2d8416b407f8d7a022425d827d00fe0c3c0338a450222011c09340898976022403b86288113022403f827d061e019c522830b070a0e2c51880b5975a062c1b8828e811312ec13e807f061e0c2c0444023809e331c078810f003e008c0a68faa8113019c52286a7056e1b1c521879f16262f144a7855f16c228e43b683591e8901fe088860f04fa12ec1858443057205ec0a082b70d8e2eb436486bd0916062c177859d016a1e7429c8e1300be031c35386c7091605ec0a0830b0976183c088844304fa0ae45d686c90d7a0adc0c582ef0b3a02d429c879d1c260d640a187730f2203d40cc8005129e219409586770972082c3c584650dae177436f86e102be01fc31481851d1e21d44538d850c16193c3c881d901120bf40aa817502f2007428d80e109090616370823504721a5c75885570aca04fc40a882f1b8e07ac17e415f82f60504363830b0976) (ReplayFast.packedGroup 6 0x110c0f9c2bb0332075e3ae8040818b006c15c8493091612e405f80c509e60b54169861d170a23c44a188410ee61a9c35a86b303362d5441888510992012c10e40e1856e0cdc07041d38f8a2d54353807f171216bc2a58bdc8383159449041a186ce159c0628404824b0d940dc842481cf1b9459b406981ce28cc02381a114ee29e40348125150101a600d865914fe25ec2eb879f00d106a659785eb0f3e2d8459a845b000a22cc2d189df094604fc2208331044e0f9c2d541a1829a28ca0c9c06705761d64532418196720d7c27a82b281cf0494073414b8b72388a092c01b0eaa133c1bf8cfb176601ac60240e781ce2ad40238125099e052c32b8e070302064a0cfc75d14c9064e0738eec8297006c559879f0a4a2a1c0a68b1f125a2d840028a650f8a388c0c785af1fde204c1ac8f0c81cf011c0a580e70cb2197c0c940e7808e04940a580e7099e067c55e85fb1c46008405485af1fde0cdc52d84d3055e28b415c8fbf16be1a9c36b8eae833f0534023879f163e24b4499892b16fa2d8472a88f9168a2bac5df8b35068a038c0c985fb08b617ac12f81d1027e110441a82a91faa07a445a8b270836010c6d38991142d064e2678a250d060606027804308a210a448f8c0e81cf006c2678ac9157619642fd80e70f3a388c01080a90b5e3fbc19b8a5909a60abc51582b91f7e32245af40e7803617ec32c899b0a0a053439f892d126624ac72a88f9168a2bac12f8181116a134c26b82c30b5e31cc52c8fd501cd060600d82bb057229b40abc99114b1052e092814d008e05040a586591de105361078e230086073c2f28fd082972ddc2678b1f125a2df45df80e30a4a28743e2818f004e3e941e6414180360eca094c4cf17ba17e42a28fee824b006c522804705de36bc521879f0152001c5178b1f125a2dcc09284ed0aae134c00d8971148639bc1e9412580362d845be8a430f3e0bbc7448a3b017615a42788618814b1f145aa82b7004e1a9c65786d70dde060421e4047814e272c02384550886105424284d1014a001c24981250dd6009c22a848509a2065c00d84c9036e1bac24982b9099e19ac22a848b09721f146078e2309da1c8c2a585930d4e046407a835f12820e2c42e819e8233229447388590231049600d82b9082a122c02085cb114a239c49e88590f8a303c2a5877306b2384c26481b70233300430f40a5808e1154242866b09a204643758c77127e029208cc047088601042e5801b0916303c08c854b03320d7c091c48d1e5d04663e28c0f06420c0c1cd8669025102ce24688591281011e02380a78f621bcc3aa866b099e01cc39587231eae09c460285ee80d32c7c4968433000a3f3c53d404780d228cc5408a77008e1bac013801b14fe1e7c5198a1b0cbe04747e74047803629fc3cf8a7705d202ec0bf8047143501a64e5801b0a4a029c03480b30dd60ecc5438a9112fe038c0138a1c81c71e7c32f81b703ae24b45be8b611702395459a834512d2399409f843b03810306375866d0dfe324c0a640b783ea02dc50b40b3814e272c00d85251d1a0ecc5438a911b0e1aa43cf817f143a011e02784bf008d01a60038069041d029e29289cb146901ee26480698f8a0adc18f834f0bd1019615a80c08037019400d86c700f5006e032871700ca052c3a7801b0e9a065c2568065024a303a00dc68500d2029c059801b1f1502ce0538f668037029c059801b04f60ae4034820f0246038a00dc0690166083c00d827a81c71d34540401b8ea6006a059c0671489029e03287bd0efe133c0c78c0f014e3ed42c08cab054a2dec15a8fa50e060eec1ed40a7831e1ef460784cf0cd60ac46558299106d006e032818f014e02cc00d8a488167048c2928be31bc202a61908020814f063c517801b8642006a032c0a9014e0192054c74f0e9a1a140a081970282038c3a9806d033213042cc8147015201940348d63038a02cc20640a98e9e1d340a085cb095a10540cb814108aa130403484c901c6124c25c86850ea61534269859900da066411888a7109a1b8436f88d105ea343c080853b0a7a116408c8117003a02a40ed81a082830194071803a80cb1d340a08ba500c905063a781410886065c26080e3000e12b42e58041082a124c15c8069099212e434285990ea606641c58bc10846055c32b89cb090a10bc26c81d916a6311a0abc38b0b3206dc15c861b1f7e239c4788b4515d6222c5a88b830f1619ec69982db0dc2076c1ae815680cb1d343a78141032e01940a0844301c6124c15c84c10ea61a140f981990b32051a032c74d0e9e05040cb841508aa103422180690992038c24984ad00ca05ae4e58422828f05ac2564141828e2e940a386c70ea61d3c0718069081a0c242418eb308321d343f88e81028228844308aa2828f038c03481470e9a1d4c005819302a206a455a8e2714c906a63a98be30e9e1d34003806903a6296c51685ed1a0629bc0db85fd1396313455e883b10ca23d40d48afb02b22d9c0fec6db071208ba0e9c7a31c4e29a450c81fd0bfa197c63a41938016038c3a9874f0e9a01a45108a4f15562a945318861052d051e342800b1396051c3a680e3000e01a43b18e0703261a1c740852906121e8c4bd8a3314ee286c2508a790572015c7bf817f1e0a078c12e8223126606bc23a87dd010e04dc1f9419380d2185c3d185290621)) (q (ReplayFast.packedGroup 6 0xaec246815197e6088a058c1d9016230e208ec22d14c900b64e5802c821f006c15c8156805b00b400540e38362184c16883f5116900b601680330ad6303a03cc66d0d4e02ec3758dc8805b038c019802d156a01e400d8ab3021e195c08e81511541047600d8ab30f8a303c08b854b1bd6017c3b582b5127a330c5a286d717fa2c8c4818b33150d043e00d8ab316c6152c2a88c0f154102de3e2818f1e1a043a03cc01b156600cc35381ec805b01e401685ed00362b2451688ad125a2df47948ac3023a02ae3ae8a6e8097149c555402d80f200cc016804b0156195c32f80b71442054679386d7026f368c00540b78f8a303c08b854b1bd6017c3b582b5127a330c5a286d717fa2c8c4818b33143902ae31a84e50e7e2d8c496855116fa0014698843300c228643ae8a2680c32d8c2ae873f125a2df4698855b16c22cd40e88855106a04fc0cd892b15d62d1449987dd11662e040db817f038609fc39783bf1faa2ec411280ab0b4a25e4620404b803600b403c860514563aec33f873f00c21cbc3988dab0bfa18042ff892d044622cc5d081370036181439f892b168a24b44398a2b016e012a09bc01b08e611ac29d85a31aea2a3a05bc01b06b6042a025c01b026e266c0e8813f10962204113836b0156276c1aa8787050a08f2016c0790c6a00cc27281f30e7e0544496893312562df45c087dd168a2bac016804b0176001405b8187033b1ad439f892d16c2277c35981d110aa0a9c0d2883503361aa44958aeb168a24cc3ee8b81036e070c10a81af1faa076c3b4822505f6169419a404b80361cfc4968b7d170200b44958aeb168a18d475d8a5905723f54025857515520ffc2cc86ab08ea11dc0ce83348097006c52c873f125a2e045d881af026e09944958b4515d63f540fa8a2b12661f7431a804b0d562b041e7875d16b507ce00d86a70c0a07b605d8d75022e002a0a8c2f100f218d401984e50e7e24b4499892b16fa2d845c087dd168a00b40a889df01761ad4359800503a220d442a8187038706dc13f82a7042a000c0f641878eba28620a8c01b02a215d453689910c91054635381178f8a19ac60784cf106e37aa025cb7d07e607442fe88550c3a08741fc804b0cd634ea03cc1170066054403c851282a3133c336804f030e11442088edc82770e1466f41178036045c50a8151027615d41168a308277006c5218a3b115a24b45b0876d0cbe2d8c5be8971006613942eb813b09da22820a8c01b1486050e27680ba822f006c51d8a150cbe290c08b814316c5045e00d8a3b142a22b449a88df12562d1432f8117145e29144b88a4301761acc0a8871903e615d451c83690b3233a409a88d5038507ce37586a70f8a03ea0c0c75d1461054600d81438a96303c1fd41179476391450a865f00361cfc4968b611486045c51c81510286057e660822c8287006c1028a42822f006c521811703962d8a09dc13b0c361764130826a82330abc00f411780361f1452186a701761bac07dc4cf0cd61c8a023c5cb08722292019c01b0232001c17880470916115401984c10abe110c25c80fb0efe0dfc3aa875909a6010425685cb03320d7c3b9893d10e2222c0d6850d0782040418c853d09363a3c08b828b073103ee00d8047006616140cb8119000e03ec22141198036011c2458455006613042af8443081a04641bf87550eb206b426980410b96066428e835f1e5d046600d8047088600cc22a840d045e122c260855f082a065c2c289cb084617ec07d84930286132434182b713fe06ac0af80410ad204644a184e910ba0b7a0a1c5fb167e06dc22540fb881a01a44c8804d0331038e72280e1028501d64c88a62808f00cc023800701c601d451940e38066011c0038da500eb083c034c1050819011e00d8033008e29d45198a7714fe1e94206806915020dfc3aa89cb0aa202ec1948a7880d3006c2068a7f14ea1e944bd802f14f2196439f892d126624ac5b0800511f22d145758b3519e2106405184411faa2644524404780663a9400d80331b4a011c2948aa9154619642fd806906fe1d543ac84d3017610646ef818080d3006c2fd86590a52261c554840d0b0a3a0439f80e3125a24cc4958a2116c223e45a28aeb020a2cd41a2825f06123f4c2204047805e00ce07d8075061601a422a8443082a011c10b84c90132006c0cb87c50616108c2fd848b036e196c711818f0042164c24285c909a2254445288e710b2187430d84f505c20d643b3803281f701a422182bb033201d4003804701f61a0c0f940fb80360aec0cc87c5059a0b3c267848b10b6152c3ae8041186603ea11bc255099108be15d82b908da066203ac07500d2011c2118167882a196c11740c585ba2e643b9407580ea133c0348047082a108c2fd8455088603141fc84e709ea22d445288f510b20b7c0db84c9004e059c01f40c580ea011c03484150846115422180c5045f132410bc0e116a903162fd81b716761de447384e9114901d6034804708461054062865b0992195c22182b909260aec0cc84cf05c6013c03a802683e71f141cd8b55004e0adc18f8c090cd20d3c18a89ee818b110c15f82bd084617ec22a84b9018a0ff411387e503e600ac15c8493057606643e2839b1fa2306426482a3036e0c4a062c01b08860aec0cc8733084617ec22a848b018a085c30c88ef0fbe13dc2ab822c842f) (q (ReplayFast.packedGroup 6 0x2c001892d163e3dfc19b8657056e03344fd4003806613940168061147a2d8459a898f154618dc6788081170206940018005045a299a040c033005a018451e800b1546020404cc6571c0e014e15b8105066e073c253804f01f207bc0294081931e2c7c496892b16c2001431b8cf1166a299c0cd8913045a2d142cc80490aa2020419a4011803601842c2802d0066290c55d8ac90132002c0878011045a006c32c873f125a24cc47c892b168a039c2fd825f15523ee40858ce902ad004600d8abb0cb21cfc4968b7d1702043c3998e05126623e44958b4501ce17ec12f8aeb10e62aa45368ce70402020c40d884b002229645ad867b0c1a26845ae81e50261004600d8abb0cb21cfc4958b450bf624cc47c825f01ce2aa46738201125a043c282820b120a139417880110d0e042c2718d3d02f9042e26f810a8023006c55d825f043e20cc10388a3158232947dc801113a5043e00d8abb0cb21cfc49685fb19fe22d453682b914b20c7c70581d916861d746524099803600b455d865900c2161439f85fb125a2e045be8a4313363aec33f85750baa3dbc23a83ff021e002a030c061005a019c0ce82550eaa02ec0c08659035223d404c85b90a32106c5cb86d7023e375c74140998eaa02643ac81de81331d641bf84d90bf619640ed8a191f7e02641908a4683b717ec15d835f114e06be4a181cb0ee506a65be80050f561d6450c419d842e006c0308033005a019c0c086590efe175c5158ebb033a20ec4968f7f0f4e25744af87ed10ae00ac10e8c0f04a637aa0cec01b14561ec40c08b7d0f561a9c182418187c23f4400d8755156e2aec512853111e22d4472c875914cd05fe26f829c82cb1ad43b682610c35058632c8b1f12562d1449988f9125a1e7c0aa8363172105565b0879f15aa19642fd825f08b611041468bde82531f14094403f899e009c621803e8253384c1498e108217006c5c08b7d0bf619644cd8207043e244407688b51c0a0bec0d886b91631018610b8060820f1f1409480bd9c2e2d52043c0271d0e1bba030c02d0066381c085808702c201843ce879f157a28b42fd80bd11ea133c7118c0f1bd61b0c46586d70dde318c0bc828f14b502f63cf8005015501860b0810b005a01847bf892d16fa28b4703800514de2efc49987dd045a2df40db8b6112d22cd44ef80bc80c3042c0438161005a00cc7bf892d1c0e2df45df892b168a24cc47c87c500c2041c2fd825f02ca2d8459a8155031216ec22085f313be15aa08cc7c50dde1c8c39284c70231041e7bf892d000a282a030ce071efe24b45be8bbf125622fc5a2893311f21f7400280610bf6097c0838a19143a05fc11641079efe24b470389330fba24ac5a28b7d177e01842fd88f904be0014083892d16fa06dc59d83f91c0e2efc49588bf168a24cc47c817f0ad613ea0bfc5fb09b222d415f81a880c300142728a2514ce06dc13f822d033a01820b0c08702c206020b7c28702cb1bbc3e281f282c3042c0168a3d1c0e29140198b1f12561e7c50a8aeb093a28bc5a287c51c460a3c2c983850f11049e26c84db09ba15ac12d8bdd05422eba043c10b005a381c2eb803309ca39dc05d812702ca1e743cf8ac3145a14c40db88e711e22c6c575884116a23964537816f1522264455e815914b60ccc15c81e315f6318c0b082db042a021c36d83d082df063c60782930ad637ac70884d9056a0f7c7df832114b5059605d8e771c0e3dfc0bf892d12da10cc5134127817600b47038a45147a28fc50a81270f3e2c7c5a18c41076e24b449581e103ba2df45b08905168a37fc46d876d16221e1c1a082208217006c016803314862aec75d8ac902ca1e740b781af0215034e0948deb0af21b0c15a81db01a6312c377410b8036042a0d7c01b0d0e28ac0d78865093a070c52c41f38252385c0edc4cf0f3204a20e1ce23181e0a3c6f583a30d860ad478141af8036266c5be8b810f562cec6b588f708ea0d741f9416f803605943ce8ebb005a290c019816f003629b45608ac914562aec70381af11ea065471541af803629b44cd8b7d17021eac35583ff057229640cac39b051d05be00d8ac115922aec515899b1c0e218452c81af02de23d469e819482df0aec2fd8b7d170233fc3d58b3b1c9623dc16f83e50d560d74056816e835f006c5608ac91576218452c8ca513362a3c0d788f5129e0654284878b070a0a3a0d7c2bb0bf62df45c08bb919fe1eac72588f709ba1aac1ae816f834a356c1214165803600b455d85fb1456290c7038f7f0cfe24b4499892b16fa2e0447c8b4502ca006c3438abb14563aec59d84751486042c00d899b035e35ac1f9416580362aec2fd8ac904be039c6528c410f0e318c0b289db089100b600d8033005a1e740b781170c8905be00d802d038605bc3aa85848387070c0b786f303b612dc00541db803600b40b781c30eb218fc03381f30f4a2a940ed8a2083e7070c0b786f31b4607b600d864883bf287452f8a8b03b725045a5853082df05bc01641c3803600b42c2816f8f3a04de01981178cd6133c60781171bd609dc138872b17fa062417940738036070a016c02d00e61bcc09b4073805a1bcc3d884cf00e616fc679816e838724ac24681de8007000c17d41af86ba1f820c3c7590036266c3aa8ac11b5619fc35586ad03f220340338a2b115a24ac01984e514da) (ReplayFast.packedGroup 6 0x1740718893052904ae07a865b0992195c098819701c200741248492805b000c00984850a1a04c40cb84c10886105407084b9006600b404081990eba12b42e580b1128624f43ec8b451b6a3ca446a87850362132436f8e4509260ae465888a5044a136c1a640b181c202b60eb815e810304c40cb844301c200e4095806b9c8a124a016c0e109ca108c01681d70eba17740c2402d888603840cc802d0d521b640404013800600cc20a8013006b00d40b54051872e08341c88786806b195c31a865b00a6132200ec00510ca05d431c867a802f005c24940138a0a04c40018197098210540198051084601ac02084ad0b96004c0018443082a038425c8033006a250c49e87d918b22d147948db5137613240d581b11c8a124c15c8163114a0f9405685991e4e138446a86df003902b628284e502da02c40c840358006057c07040138262000c0cb84c10886105407084b9006613940cc803505760d7c3f18425128606c43ec88a7025626ec05683e51c8a004c41289e3092501ae3ae8003006610540288423032e110c0708199000a2194095866d1c8a238424981d90cf5006e00d806a8327006c2c64187803616220c0c01b0a6905f600d81be82af006c7c24151803618fa09ec01b194904ce00d867c8263006c2c2412d803638aa095c01b0ae9047e00d8b5a823b006c7354115803614e2085c01b158103de00d8a5881c3006c24540df8036290a06bc01b14fd033600d8aba818b006c55440ab80362b22052c01b151d026e00d83828133006c5594083803629b2028c01b0b0a065c2608443091618d40288041095a177479381b5010317ec15d800506be05d449288f5129e109412f89d301ce339c0d8862280a3006c0cb858509821394343875d005b006c2fd8443091612e40cc82bb000a0d7c47a894f04be039c673821f01060894405884b005a1db401a8425128624f466788a710e238240968bf2805b0d7c15d86b5002233c42b1893d080a2ea4438812d1915004635a83788007000c0088755005a39dc0c9803300a2006c1bf8ab30eaa02ec54384d9114e250c04087b3060a063c1498e2304521b52040c01b15662a843228cc080a3006c0168011000628ec55980330eb229940028865125a01442dc8b5717d2037c3ba811f0a3e0e146108a5080a3006c3228f7f0d06014a008c01b00062acc55a879f1476262c0168011010201447928e77155e0c3c055894e80a3006c0288003156a00b4559803301362c7c04c892c8137381c5aa8e17010d026600d8003156600440408a8709b22ad42d180510f3e00b4556898b00662c7c620892b0dc62d1425180a5144602645288f59196209a445a4099870a1f14147408180360044028800315662ad401680991e4a39dc55780bb0102026a055c0bb16c224144ef85690a561a6c2ad81a508b214cc07688b481371e7c58f8c4116c624b42978f1a8133014401680330132041c70340998036000c5598ab514762c7c4968005033d00460288003005a28ec0088081842e381a008c01b15662ad40088b1e80c3086c62040518016000c550802d0066026400d800315662ad43cf802d155a28ec4c58b1f125a24ac49a8b61168a237c67880a300a209f42cc8551198223747dc86e508fa11c404d85e280a3006c0018ab515662c7c51d8011925a001408e4003803600b4030800306fe004431e8abb154615443aa80bb0b2a002c19786fb0f6603840284011803617ec32c800300ce0184019875500221e743ac863f01022b04062883b11ea002c0d686410dba02ac5158b6718c607f406b40c58036000c030801106fe17ec03387590c7e0aec45a84d90c6602043ce86590066355451580ab81c20dca040c01b0022018400180670eb218fc3aa865900661e9405d8aa51bbe0d7c03983f9137623c44768b51128a2f3c16e407389f613fc2a580bf0189004600d803309ca0184001837f00ce19643aa873f125a00b45be8bbf00222aa45c08b730eb229b4039812b0aa60d740998115027a02fc27f84fd090e1632039c01b00661394030800306fe019c32c87550e7e24b40168b7d177e00442fd807309b22a3c3ac8a6d0f66137c270873315822aa449988f9030e08ec52c83a7084e07244b180f680232d8405d8cc108662a92001c01b00c2161401680330022000c04080cd1556153c32c873f125a00145378b7d177e042c055410f99d6079c2a340ab8bf6196439f892d116a2df45b0816519e204140d28891000a139405589c707ca1002085c2b91322296a082c6b30ac22d8a066c6590e7e24b42fd8b7d16c205940168bbf12562d1449988f91166018401984e508b6097c2f580cd19e20c940d2805d03f21684674880b10662264451878915fa05740058505020a042c08784e303d20fa4593410f89be154422e853e82171ccc0a841058066018432c873f005a24b45be8bbf0bf62d840b2800512562d1449988f9019a33c419285a119d2002c45a810b0f120e1411681048217154410c41059a6e2f8a066c6590e7e24b400284e508661734531409f8ac6166426f853f0bc6027c22e40818036018451c80030cb200b42c2873f125a2df45df8b61002202040fd856303e228c2040c01b1472291432c85fb0b0a1cfc4968b7d16c205944958b45126623e419285a119ce3104518875d1e55000e00d801100c216140168033157a)))) (q (q (ReplayFast.packedGroup 6 0x6401780031ca20062011c2ff125e35f200cc1310006004c00c80570046110c0cb819908aa1304070840d0a4608bc4c8802d129e2d843ae80411b7900b624980e10abe132421180a319d21d7425680410bba032c3018dbd07222e244a184d509ae314c081402380263a04098801900ae004c0168aa31472288432e873f126624ac3ee88f9168a2bac5518a210cba03142068075149e37cc1e58fd503661134011402d8262004c00c80570a5228cc53c8a5d1436197439f893312561f745a28aeb14ea028c50d865d01ae10344c88a490be20f2c7ea81b3004708341e886788033004c00182b70cee103419b81cf13fe013c03481a304120254011841302e1005e499892b11f22d140c14013962a000a008c5770ae601c2001c003002600cc00880170845004600180110eaa01042218013082a08dc21c80e1124a0d7c1d040118022004c01980178f8a045a008c0030022108c0b38012802300643ce80110066045c00940118006065c00c879d0026110c20a80e10066108c00884ad002e13240db8f2911ce23c458d8b51193e2c8424981950331005e0018197002200d40098033002e014c001848509b2168c2ee84ad0082105421185fb088612e415d802d1f6e0d242a588b10201005e0018197002212b4020842300321e74009803300a600cc0098003082a17ec22180e1000a0d7c47a894f007e005c1fc854b186626ea00bcbdd099e009c34185931fde0a24232829f002d00460018415084617ec0cb8019006a03840098443006600442648047090a136405980f4808f1e7402380d30331011e2648415084617ec070835f061a05bc24940118006108c0cb80130066011c0948013006602f400840478066041c0094035802600cc2b5802d981e004a008c00301c2110c0cc835f057610540088925005a1322008c003082a17ec07084430332001447a8485083e20ec15d84b900661394359802d099206dc4a0815910be21644768871114a2cec26d8011006a223c200403581c2110c0cc835f05420894089857e8023250442c8871036e1acc35a800510760044146813f10a23a3c1fa82a7180500b604380128033000c0cb8019090a00b401984e50006110c25c80130bae105407084ad0866253c02081250b9600d42d184d909462c8c46a85dd0dbe011c0cc806b099206dc79484251b2a239c1b382bd057e222c0578330806b004c3e2803309ca000c22184b90bae105407084ad0866253c02085cb0ad600d402881b480d7004c094803280a3110c07082bb06be1f8c2128943127a06dc45384c90a2201aa01ac4ad0846086c57e402d800600640cb8003090a004c221802d09da168c01a80f5008f110c070835f00722f0c24980d100f500d620a80e1097201e4023402d80261f140018485088610540708033084617ec0168035033208b42d184d900a2156c3b58bef128611ac1274051800612140198013082a110c3e28423005a00d40cc822d09b2038409285fb0972014426481b70f563efc21288e706ce2d1458d88bf114a069425185a901ce03b4224841d0b55014600184850066004c20a84430f8a108c0168053006b03842fd84b9057600141af87e311ea253c2128943083e06c409388a6805b000c20a84230d0e121407086b50d6613b43ae84d90b4617ec22180e10972066401a82bb04de15746d686e3051900660018197003200cc0018443002610540708041005a2f24028819900e613240db842506b202da039c0330026000c028805382520662028c00308861054070835f0fc6109449e81b716d601ac264402d89ca110c25c85d701c212b4219894f11ea334421140198006065c00c80130006110c276841501ea1a1c07084b906be00b42128423036e0304264402d8bf60aec002835f0fc623d44a78425128624f412f80e7037206c43ec88a710e200b42ec817e8033004c0018443082a038425c84ed00320304023c4c901ea06dc002849101a220ec4a7855d0f121e1c5b880110b4e0a0411240198006038420a84ed0d661ad43438443084617ec00c875d006b110c07084b90332155415d8491128624f40d888a710e205fa00cc4150846038435986b50972157400880f50bf6001447a894f04be039c1468bdf0449004e00184430066004c00c875500821304070837f0aa210540288035090a1364023893d0ee60d7c3ac815080a31d542e584c101c20dfc2a884150eaa10e402080e10eb206641af877312861f6430c83f900e500b615d8b8905f6091419c401980061304070801306fe1544221841500661d5402085cb087215a45c4894309b212144e5837f098203842a887550082110c21c8b890fb2108c3d584c90032195c1bf84d900a6121200cc7d90eaa010430c83f901c2110c21c875903320d7c0394013805a000c009850d0262130422180e10066038c040819903ae0064133894e8033000c01980e10982065c09880130a1a1214221802d01c602040cc875d0b9612b420a84b909ca1e2446a87850dbe02b44a1893d10ba222c0958493057232c44538051043e136c26e8807048606c400c82db06ce2fca095c199090a0384178844902ba08b42a88bb4815b04c428680e109820204056819881c712142868131032e130420a80e10972139421185fb0256010425685dd1e7e30dc4a8894f0ac2158c3ec8b61120a060459a8b11027e) (q (ReplayFast.packedGroup 6 0x37cc32e82f91662190a015c35f0aa21e9429480310e31008e3d98677056e0cdc7ef822b175a062c05c80f8803303843b9893d10e225141268199092612e4211860301ba147421584e109be0e1c12d823908de0d4a00bc001002e0064206801d8ce60c840c780b91ead006600b80011cf2044200bc0010eaa1d64033837f035a00bc00b80e10846121421c84ad0082066426c860306be229449e87730aa2006426040178002005c00cc3a70f660a4c1088c18802f00040d6800a80030074023808f007200fc029801d008e0dc400b86350032000c3078087004600b422184550926010426484ad01c20ae424285a300a2155c25c8e23000220ec43288c1129e00ac304860b006e1e2c17b8b830dc2031a01bc60b0c1212142d180e1070a1e041c98391006e123c22b852d0a7605cc46988b1049a251c34f877304663ef201bc0c700b2087a015c0e10aae12e445388a911a2250c3ef82f50a761dcc22c836706ca074402e81a510aa240444987e90cc2100c01584f7006e0872000c557057222e45b088b303aa22d43b982f50a760d9c1b28091000202ba028c55717de01fc34a8c78805b05043cf818f0f8a0dc43288e8d1a7e388c2a5859300e614944bf8a35057201440d08865129e1e14016851717de1a5403f407386e228cc53882b900a2253c59186d701f61a9c2228bee80a32d8445988b50ed61a3c29d40398006006400b8075007e014c00e8047011e2f8c1b88e23181e164c2a5803901c212e4221819908aa124c02084ad06be00141c5877304ae253c204893d1b0a1e2c305887111160b9201cc1410f3e1944028852514be00e451a4051946600e452e403f8032000c00b80278f8a063c19080eb004e024c18140278cc62ff400f864f1f1e131c0ff84350e4631245d680c9021100764e58017802e007402980190006009c023800f8cea133c24284d90f8a108c0cb8443181e388c007839f02e61d7425680410bba38f4301872300be00fa007ce23181e19d4267848509b2065c2d187c5084600d429684ad0082177404e84b10c062eb402f8447028a0fe4007894f0f160e1401fc66906ae0c84119849305720d22007c0e108aa155c45c8b61048e003a00bc0190006005c013813919a9009e001801900a2007200bc019003a000c09c801700a2050200bc019000604e400e8053004e390477980191c82000c0ad879f0f8a0cfc00b8073125a2d846f386a7038e1d7471e401782721f1453880171436168c35e865d038e1b5c62040278272014477980510cea00d43cf81390f8a0cfc01f8557004e01cc496893312562d8447c8b451bce1a9c17e8b231516060c50e40278f8a01f45aa82b7004e38443538bad0dae04ec5e240518cea1f1404a8021008638441e38f3080871f14711818f1e1a3fba01fc33f0242005a00ec03f032e0074029801903121f140cc80e10886001443282bb0846024c00181391c82303c7118343003605dc0bc84c91a46124c190810907b2053c04d403f803a0064001803f0272390466a403f803a0064021803f146614947208a348087007400c8003008604e402881890f8a133c594814080a31e7c1af82bb03121f142678e87165217dc2a5859302ee101401c80bf0ca20c84084404383121f1401f8a5d099e2ca4773401d803a0664001801900a6110c070835f0576108c0cb8675027211542ab8035095a01042ee81470c0614da00ec019000604e400e81410032000c09c801d1b9e007400c80030272335400e8019000602b42a580530f3e04e433a87c5006a388c2c9852d1d1a027425a86a7004e1dac49e8b4515fa1e2413680d114cd007600c8003027202b42a58053003a2af45228a6f1502134c055835f0cea1f1401a8ac30c06123449e87731c461a9c03d8fee803b00640018053003a037c041813901ae134c15d80cd0cea00d409e810b0e9223d4496894f00a21ce408580cd1112106c05480430259014639f8ae50cba02ca00ec019015a152c029801d147a000c09c8a3309a628c44b8879f0cea152c3e28035147e180c028865d142a01f415b8b5503a6061c02f8be3031a31aa028c79f163e2d8c38c893312560d8c47c8b451df211ea00ec79f00a20d7c38c8005129e1e7c00e8e230152164c766401d8f3e197400e80b38152008419b8a1680a3000c5338675006a014458f865d14320cdc01040518f3e24b40288b6111d62d52056cc0f0031025626787c51a7e17bc0c68fef175a01ee157827280a7000c029807b0031021e3e2807d1c22384a03dc4cf0f8a388c60785b50ae2046c5fe83ee80f315ac5ee40758cc60bfc35e8f4306e9014e116805280e72c7c292865d143901c63e28e23031e303c2d885b50236195400f401781ae286c53d865d002e2c7a029c0470032000c0298a81032e013c5bb4053808e00640018053088611540cc80e106be0aec211804f00d612b402086030b9206ba029c053008e0064038814080d71f1433a84cf0d7a00d413981890b6a0ad4035407180061e7c0388dcf000a3ba2038c7c5099e253c7118c0f0b2615c408d8785175a1b5c465406b823617d2029c019009e000a028c92d126624ac00288f9168a299c50c818314d1013e3e285af17ba013c2b88bac809f1f142d78bdd04e60ad408d4047803200fe09c8002806b1af408c402f9ca2000a016c1f51faa0e5c2ed820c8033) (ReplayFast.packedGroup 6 0x21401d402b8aba00aa018ce8b000100be6f780008007000401d8feb000500260008009007500b66d48000804f009c00040038006005c0008003001606b401d402b86c61dca014c31b0001000e0008003004f009c01d401380021f142b584ed00522eb40098f69038a105c6038e21056a09e4120802b098e030c00f402b8f8a232c18385ee802700a40158bad005a000420b840f0c4e004a016c0010ad618c428085c70116133422f8624805300042b5818d06f6036c0a985011b7600a2015c0fd0001009e00083170cea098a011c001062e30d4193857304a1004e04582ec800b35bc0004003800a000c0a080010026001404c80cd0cb217ec00180a50156020c39f892d125622cc5a2800b004613642d184a3116a072c11f40238006001404c80ab001615ac06686590f8a13b409e8060800b00143cf800315223c040008005002705a40984005800200ec0018013150e3afc000800300260014005802700022ad4543800b0b460c5c61a8c410dae3a1465787c505b2232c078400580020014011402781d2381a011c0030015004e001801315121714000802300020c5c39f892d1bba2adc017800a8047011470340138006004c5488f010006004c548800d0095004e0098022802b159c02d40138cb21cfc4968b7d177e058422d892b168a17ec5b08165126623e400980148047000c52f800b001a3bba00ec0010b5e1f140c7832d011a17ca001c001000600ea00cc00105b21f1418b834f0d4e02ec3778728800702a400140158286196439f892d16fa17ec5b0816512562d8c3b68dff06c616b41fe813f09d601ba001c0030056000c75580031d02005470381311efe24b45be8bbf125624cc47c800308323b8c0988b6115aa2d1400c801302c213b46cc401580d2000e001800d82d20002002c56b1b51000e00185050262005400680071efe381c4968933125624d45b98b7d16c222cc47c8b4511be2efc011800514ce291c5378a1914c629941e4845b193e205c67486b70aa216642208135025e0072011ce0702623dfc4968b7d177e24ac575893311f22d840118027157a296c55582ab145a173c2fd82c1020a07ec40b8c6315f6066c24f8386804f381c0988f7f125a2df45df892b15d62d1449988f9004e2ab4511849d14a1009e5b0813115aa009c5518a5300aa04140fd8ce7058235342cf8488804f2d8456a80131442127452740238002381c0988f7f125a2df45df892b168a24cc47c8a67148e29bc50c8a6314ca205c67480a30882158c38c83591d15003609880cd010602ac04c80c501ee047c32c873f125a24ac5a28aeb0f0e339c006400582621cfc4958b45000a2ad45508a5107162d72002c1310e7e24b45be8bbf12562bac5a2893311f22d84002836106c6008c55e8a5b155617ec16081050092043c45a81a503a20bec48b83ea804704c40b08aa30b32015200ec09f07a5006609886590e7e24ac5a28b430f0e07641c28300802b001c007c00101423f1a003c04500010016098873f0e3224b4499892b0aa2157447c8b451546261c55581551541000e16580018002001c00180050f8a009c09b40058002001c001830b1c8a005400c80e108861304002837f0eaa1d641d386730aa212b4020819906be1dcc6cd89431ec21f6432b86631e521052002c0190002000c003830b000a198c007819906062e4c0de86f5189210d47c7400f8032000400180071c8a110c0cb81310099001600c81970262000400180071c8a005422184c101c20bc4185841508f206dc04081990606382c5c986f503fe312421a875d0c9a12b432b8db515ba02c2001c0050006000400e8006800b0014000800700061d543ac806706fe008c10780e10872108c26084ad008206642a8860306be06b43b98485001e250a011c001000e0c2c3d983a70eb20adc7dd83dd023a0524191400f89b2229a002c001000e000c3aa875900ce0dfc18587b3074e003c0708423098201040cc84150aa20d7c3b989430fb21eac00284c8801f000c0008007074e1ecc3ac80670616083c002c2b71f7604740ab82b70f6606b43398fdf1e060ab2001c001000e0c2c0118005000600b424284230886038409c8c0f08aa152c268800f03320d7c01884ad0082180c09140318cea303c09c818f006a01ac077801b021221141ca400f8046001409c802d0006003c038400580461f140168197088603840008007006606540cc8005129e1f141478e23005e0e142c985dd0f1500b60168003146a008c01881390bbd00c601187c5000600b451a8a45006600c42c985a300f100c60168a3b006600040118a4501be1e7c0038c0f005e152c795843e805f1f140e1402d8046053400040238046000c00c81310002001c185802d00ae06641cd80b518da1032016c0770819008e00180190846121420a85fb006613040cb844301c204c40008007021a005402b865b03321d740be84ad01120fc200cc0030015004e5b081fb19ce0c92001c00101ca001a000c0010006004c0dd8017831e1ecc2678c0f1c462ecc02f85bd1eae3a0c3c64013802e0004033875506fe1dfc3ac8bf70026008c07084ad0082066422a835f0aae2f6c00c40238002052c009800117b6008c015c0d70a520312011c0010eaa019c3ac80131d66005c3bf8bf706fe000c01184191dc600ac527800511ea2194301802b1442))) (q (ReplayFast.packedGroup 5 0x8c42e488e70dc61b94468881705060b14410401d899e1f1442d801b00390086001805d00b6108c20a865b08aa134c2ab85fb032e12b402081470bba0c6416482c711ce24f440b89c3005610ea00ec01d127e1bba00ec037003a1b0402b401d8f8a00dc0c780eb007e07dc125831d034e009401a80270066013407f40158006003c2648001001a11542698199000e108c20a85fb032e02a4249838b03c6008461d400f800600040068455000e108c0cb800f090a168c0148014801f003c0548038802b000c26984150bf608d4118400d801a001e02d8003000210540cb84c1026215442cc80070eba000c09880010982065c2cc801508aa134c101803c802b0004022802d005e121c0c940078006016c0cb84ad0bba30da000c22d0006005422a80070f8a108c20a85fb032e0664024849300da0e2c02584c90cb6078c00e848509a22d7c61d85dd06160004607401d8006108c0f184150cb60e2c00e84ad0bba2c14010c30b0041012e00780490072001a024c007006300dc0244015801a001e11680030262130421184150bf6065c0cc8031092601b40028455000e132432d81e3009625444a7852318a6229c5b08c630c86135400a86e311290056001805b082a18dc00a404b80b6000c02e84150bf607040f5838b19ce028c3c4820d040e226c00a894318a6229c19e850f17290056001805b00ba105400a8ad5027d00c6018840d022200c6018802d0ae6012a02ec0030971016e00180e080030234000405987da000202bc097000101562e8800080a7192c00040519fb60002026c3b90001012e7108000808b2b5c000403b9e1e000201bc317000100ce1738000804f0bac000401986da0002007c32b0001002e19680008013267c00040038002000c01d899107da002a001c0030012000401d800100062e6c079800a8007000401d8feb000600040078169085a0502007c1330002011401d800f03d9000e000803b0002012c019803702d2001c66a800102d2303c00d854b004e063c3e28b590b26000c18583710f3e0064028876b17de3ba44a1893d08a62d144458789070a08fc1ec8669114e013473b4051800205a400d854b0f8a0c2c0c786a702fa00fc23f804d07b20e9437784970d4901360008359076a31f436b86a5034e311201fc00102d2006c04b40198c0e3d1400c838506b200fa025c001007600dc001830b0093000416c87c5031e03ac02385f50ada046c7108064808f16c416b403f8f3e2f0a01cc001031e3f44252803902f20ec471084cd0b0e261201cc00106761292008c00101b20bac0e6801109f900de019800a806b00041d186810cde339462440338002) (q (ReplayFast.packedGroup 4 0x303c2c3804680130004335800500c61032003cfeb0003001c00b8000800f001c002840c800f000c02d805d00020dfc26085510f66108c3aa84ad0c0601043ac81ad033201b4002845509a601fc28e88a701aa24f44688907039200ac3b9836104262fa43cd801f0dae05ea000c001000e1b24365803a800f016c0018197000e002402085dd1e4e130400087c5038e09cc71e82af003e12d47114009800219d442280530075001e1168003000e12140cb842309da12b42ee860300121154268800d022a00c47378230801b000c003848500121154268842309da12b40cb85dd0082066400684c10062124c036838b11c90026001819709da17740008009099206642118023092601b41c581e3001e31740098114801f0c2c0084007800600040cb8007009e0452003c22d0006001c00081970846066427684ad00821774006804f09810036001805d00b6180c22a855f1b7a2f144a2893d049a2d1434e80a304720d1c15082c31711001e58a8001800610540cb84230002001c3e2800d001e132432d8015090a168c3ae84ad0bba000c26480190016063c02c83d909260e142578c9e802b001c00680190085003e00c80ce801b000c02d805d000e000421184150bf6065c0cc800d08aa155c269800f0992196c00a84850b46008400e806d0a3a) (ReplayFast.packedGroup 2 0x180550001000e00180090f8a001c0028455001a134c000800b031e34fc3358e23014e006c2c98197001e172c602899901f605e436b83d9003208c2007c00100160024267818f1a7e161c0538e230cd61f1400386eb0eba31bc1488050801b002400584cf1c46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457890 : (runProg 6 (evenMask 217) (s2457890,get4 s2457890 0) p2457890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1587 96)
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
  have good : Claims4 f s2457890 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,Z4003,Z942,Z942⟩,(R Z1715 u36 36),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z296 7),Z3603,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1120 7),Z4122,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1944 70),(R u120 Z2691 120)⟩,⟨⟨(R u76 Z558 76),Z3799,(R u76 Z558 76),(R u76 Z558 76)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2168 u105 105) u122 122),Z2850⟩,⟨⟨(R u96 Z768 96),Z3920,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1523 96),Z2371,Z3220⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z4040,Z981,Z981⟩,(R Z1768 u36 36),(R Z2567 u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3668,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1158,Z4140,Z1158,Z1158⟩,(R u7 Z1978 7),(R Z2725 u61 61)⟩,⟨⟨Z612,Z3837,Z612,Z612⟩,(R u96 (R u76 Z1407 76) 96),(R (R Z2222 u105 105) u123 123),(R u120 Z2904 120)⟩,⟨⟨Z814,Z3938,Z814,Z814⟩,(R u96 Z1564 96),Z2392,Z3267⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3515,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1031,Z4060,Z1031,Z1031⟩,(R u100 Z1835 100),(R Z2616 u59 59)⟩,⟨⟨Z427,Z3718,Z427,Z427⟩,⟨(R u57 Z1229 57),Z4160,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u120 Z2040 120),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z664 70),Z3875,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1430,(R Z2301 u61 61),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z875,Z3963,Z875,Z875⟩,(R u96 Z1621 96),Z2419,(R u120 (R u96 Z3308 96) 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3570,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1074 6),Z4081,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1886,(R (R Z2668 u36 36) u56 56)⟩,⟨⟨Z490,Z3763,Z490,Z490⟩,(R Z1294 u58 58),(R u57 Z2083 57),Z2821⟩,⟨⟨(R u7 Z703 7),Z3895,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,Z2343,(R u125 Z3155 125)⟩,⟨⟨Z905,Z3983,Z905,Z905⟩,Z1640,(R u44 Z2446 44),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3413,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z950,Z4009,Z950,Z950⟩,(R u100 Z1721 100),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z303 71),Z3613,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1129 7),Z4126,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1950 70),Z2701⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3806,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,(R (R Z1374 u89 89) u123 123),(R u44 Z2175 44),(R u120 Z2888 120)⟩,⟨⟨(R u96 Z775 96),Z3924,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1546,Z2377,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨Z35,Z3486,Z35,Z35⟩,⟨Z999,Z4045,Z999,Z999⟩,(R u100 Z1774 100),Z2586⟩,⟨⟨(R u1 Z370 1),Z3686,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u96 Z1191 96),Z4145,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u71 Z1994 71),Z2758⟩,⟨⟨(R Z628 u69 69),Z3854,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u76 Z1411 76),(R u44 Z2235 44),(R u120 Z2909 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3945,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1569 96),Z2399,(R (R Z3290 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3522,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1043,Z4066,Z1043,Z1043⟩,(R (R u100 Z1847 100) u108 108),Z2627⟩,⟨⟨(R u76 Z448 76),Z3724,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u57 Z1235 57),Z4167,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z2048 100),(R u120 Z2791 120)⟩,⟨⟨(R u70 Z673 70),Z3879,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1440,(R Z2324 u105 105),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z884,Z3967,Z884,Z884⟩,(R u96 Z1625 96),Z2427,Z3318⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3577,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1086 70),Z4085,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1909 6),(R u120 Z2678 120)⟩,⟨⟨(R u76 Z501 76),Z3776,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1318 u89 89) u122 122),(R u44 Z2121 44),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1502 u32 32),Z2351,Z3178⟩,⟨⟨Z919,Z3987,Z919,Z919⟩,(R u1 Z1655 1),Z2470,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z966,Z4013,Z966,Z966⟩,(R u100 Z1730 100),Z2542⟩,⟨⟨(R u71 Z311 71),Z3635,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1144 71),Z4131,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1962 7),Z2707⟩,⟨⟨Z580,Z3817,Z580,Z580⟩,Z1384,Z2183,(R u120 Z2895 120)⟩,⟨⟨Z792,Z3928,Z792,Z792⟩,Z1552,Z2381,Z3247⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3500,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1003,Z4049,Z1003,Z1003⟩,(R u100 Z1780 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z383 1),Z3701,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u96 Z1200 96),Z4150,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u71 Z2002 71),Z2762⟩,⟨⟨(R u6 Z642 6),Z3861,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u76 Z1415 76),Z2280,(R u57 Z2927 57)⟩,⟨⟨Z854,Z3949,Z854,Z854⟩,Z1586,Z2410,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3546,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1056 u69 69),Z4070,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R u100 Z1851 100) u108 108),(R Z2643 u113 113)⟩,⟨⟨Z454,Z3737,Z454,Z454⟩,Z1274,(R u57 Z2067 57),Z2796⟩,⟨⟨(R u70 Z679 70),Z3883,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1452 u61 61),Z2332,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z894,Z3973,Z894,Z894⟩,(R u96 Z1629 96),Z2432,Z3323⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3589,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1099 70),Z4113,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1921 6),(R u100 Z2683 100)⟩,⟨⟨(R u76 Z507 76),Z3783,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1322,(R u44 Z2128 44),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z726 71),Z3907,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1510 96),Z2359,(R Z3182 u61 61)⟩,⟨⟨Z926,Z3995,Z926,Z926⟩,(R u65 Z1670 65),(R Z2483 u108 108),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z975,Z4034,Z975,Z975⟩,Z1744,(R Z2562 u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3645,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1973 7),Z2719⟩,⟨⟨Z599,Z3825,Z599,Z599⟩,Z1403,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u120 Z2899 120)⟩,⟨⟨(R u1 Z804 1),Z3934,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1559 u32 32),Z2385,Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3508,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,Z4055,Z1022,Z1022⟩,Z1789,Z2601⟩,⟨⟨(R u65 Z399 65),Z3708,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1220 57),Z4155,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2011,(R Z2777 u56 56)⟩,⟨⟨(R u6 Z651 6),Z3866,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1419 96),Z2294,(R u44 Z3069 44)⟩,⟨⟨Z863,Z3959,Z863,Z863⟩,(R u96 Z1617 96),Z2414,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3563,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1067 6),Z4075,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1869,Z2649⟩,⟨⟨(R u76 Z463 76),Z3746,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1286,(R u57 Z2076 57),Z2817⟩,⟨⟨(R u7 Z695 7),Z3887,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,Z2336,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z898,Z3977,Z898,Z898⟩,(R u96 Z1636 96),(R u44 Z2436 44),Z3331⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3595,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1105,Z4117,Z1105,Z1105⟩,Z1926,(R u100 Z2687 100)⟩,⟨⟨Z526,Z3789,Z526,Z526⟩,(R Z1346 u59 59),Z2161,(R u120 Z2840 120)⟩,⟨⟨(R u71 Z732 71),Z3912,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1518 96),Z2366,(R u125 Z3193 125)⟩,⟨⟨Z933,Z3999,Z933,Z933⟩,Z1693,(R Z2487 u108 108),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3388,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z945,Z4004,Z945,Z945⟩,(R Z1716 u36 36),(R u57 Z2499 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3606,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1124 7),Z4123,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1946 70),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u76 Z564 76),Z3801,(R u76 Z564 76),(R u76 Z564 76)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2169 u108 108) u122 122),Z2858⟩,⟨⟨Z769,Z3921,Z769,Z769⟩,Z1532,Z2372,Z3231⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3479,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z4041,Z984,Z984⟩,(R Z1769 u36 36),Z2579⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3670,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1163,Z4141,Z1163,Z1163⟩,Z1979,(R Z2726 u61 61)⟩,⟨⟨Z613,Z3839,Z613,Z613⟩,(R u96 Z1408 96),(R u44 Z2224 44),(R u120 Z2906 120)⟩,⟨⟨(R u65 Z821 65),Z3939,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1565 96),Z2394,Z3270⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3517,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z4061,Z1032,Z1032⟩,(R u100 Z1837 100),(R Z2618 u59 59)⟩,⟨⟨Z431,Z3719,Z431,Z431⟩,⟨(R u57 Z1231 57),Z4161,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z2042 100),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z667 70),Z3876,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1431,(R Z2302 u61 61),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z876,Z3964,Z876,Z876⟩,(R u96 Z1622 96),Z2420,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3572,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1076 6),Z4082,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1900 u69 69),(R u120 Z2674 120)⟩,⟨⟨Z493,Z3773,Z493,Z493⟩,(R Z1295 u58 58),Z2086,Z2823⟩,⟨⟨(R u7 Z704 7),Z3897,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1491,Z2345,Z3158⟩,⟨⟨Z907,Z3984,Z907,Z907⟩,(R u1 Z1647 1),Z2459,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3415,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z951,Z4010,Z951,Z951⟩,(R u100 Z1722 100),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z308 71),Z3620,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1130 7),Z4127,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1951 70),Z2703⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3808,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,Z1375,(R u44 Z2177 44),(R u120 Z2889 120)⟩,⟨⟨(R u96 (R u76 Z777 76) 96),Z3925,(R u96 (R u76 Z777 76) 96),(R u96 (R u76 Z777 76) 96)⟩,Z1547,Z2378,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3488,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1000,Z4046,Z1000,Z1000⟩,(R u100 Z1775 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z373 1),Z3689,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u96 Z1194 96),Z4146,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u71 Z1997 71),Z2759⟩,⟨⟨Z633,Z3858,Z633,Z633⟩,(R u96 Z1412 96),(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u120 Z2910 120)⟩,⟨⟨Z845,Z3946,Z845,Z845⟩,(R u96 Z1570 96),Z2401,(R u120 Z3292 120)⟩⟩,⟨⟨⟨Z141,Z3524,Z141,Z141⟩,⟨(R Z1051 u69 69),Z4067,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1848 100),Z2639⟩,⟨⟨(R u76 Z450 76),Z3732,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1269,(R u120 (R u100 Z2049 100) 120),(R u120 Z2792 120)⟩,⟨⟨(R u70 Z674 70),Z3880,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1442,Z2329,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z886,Z3968,Z886,Z886⟩,(R u96 Z1626 96),Z2429,Z3319⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3579,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1089 70),Z4087,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1912 6),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u76 Z503 76),Z3778,(R u76 Z503 76),(R u76 Z503 76)⟩,(R (R Z1319 u89 89) u122 122),Z2122,(R u120 Z2833 120)⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1505 u32 32),Z2356,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z921,Z3988,Z921,Z921⟩,(R u1 Z1656 1),Z2471,Z3355⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3427,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z972,Z4014,Z972,Z972⟩,(R u100 Z1731 100),Z2545⟩,⟨⟨(R u71 Z312 71),Z3641,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1146 71),Z4132,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1967 7),Z2710⟩,⟨⟨Z583,Z3820,Z583,Z583⟩,Z1390,Z2185,(R u120 Z2896 120)⟩,⟨⟨(R u1 Z795 1),Z3929,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1553,Z2382,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3501,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z4052,Z1004,Z1004⟩,Z1783,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z385 1),Z3703,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u120 Z1202 120),Z4151,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u71 Z2003 71),Z2770⟩,⟨⟨(R u6 Z644 6),Z3862,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1416,Z2281,(R u57 Z2928 57)⟩,⟨⟨Z856,Z3951,Z856,Z856⟩,(R u96 Z1614 96),Z2411,(R u120 (R u96 Z3299 96) 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3548,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1057,Z4071,Z1057,Z1057⟩,Z1852,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z457,Z3738,Z457,Z457⟩,Z1275,(R u57 Z2070 57),Z2797⟩,⟨⟨Z682,Z3884,Z682,Z682⟩,(R Z1453 u61 61),Z2333,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z895,Z3974,Z895,Z895⟩,(R u96 Z1633 96),Z2433,Z3325⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3591,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1100 70),Z4114,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1923 6),(R u120 Z2684 120)⟩,⟨⟨(R u76 Z510 76),Z3784,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1333,(R u44 Z2130 44),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z727 71),Z3908,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1511 96),Z2360,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z928,Z3996,Z928,Z928⟩,(R u65 Z1673 65),(R Z2484 u108 108),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,Z4037,Z976,Z976⟩,Z1746,(R Z2563 u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3651,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1153 71),Z4137,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1974 7),(R Z2721 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3830,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u76 Z1404 76),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u120 Z2900 120)⟩,⟨⟨(R u1 Z806 1),Z3935,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1561 96),Z2386,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3509,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1025 u5 5),Z4056,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1798,Z2607⟩,⟨⟨(R u65 Z405 65),Z3710,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1223 57),Z4156,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2013,(R Z2779 u56 56)⟩,⟨⟨(R u6 Z653 6),Z3868,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 (R u76 Z1420 76) 96),(R Z2297 u61 61),Z3070⟩,⟨⟨Z868,Z3960,Z868,Z868⟩,(R u96 Z1618 96),Z2415,(R u120 (R u96 Z3305 96) 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3564,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1069 6),Z4076,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1874 u5 5),Z2651⟩,⟨⟨Z466,Z3756,Z466,Z466⟩,(R Z1291 u58 58),(R u57 Z2078 57),Z2818⟩,⟨⟨(R u7 Z697 7),Z3888,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,Z2337,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z900,Z3978,Z900,Z900⟩,(R u96 Z1637 96),(R u44 Z2440 44),Z3333⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3596,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1110,Z4118,Z1110,Z1110⟩,(R u70 Z1935 70),Z2688⟩,⟨⟨(R u76 Z554 76),Z3791,(R u76 Z554 76),(R u76 Z554 76)⟩,(R Z1347 u59 59),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u120 Z2841 120)⟩,⟨⟨Z735,Z3917,Z735,Z735⟩,(R u96 Z1519 96),Z2367,(R u125 Z3194 125)⟩,⟨⟨Z935,Z4000,Z935,Z935⟩,Z1699,(R u57 Z2490 57),Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3390,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z947,Z4005,Z947,Z947⟩,(R Z1717 u36 36),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z301 71),Z3610,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1126 7),Z4124,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1947 70),(R u100 Z2693 100)⟩,⟨⟨(R u76 Z574 76),Z3803,(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R Z1372 u89 89) u123 123),Z2170,(R u120 Z2886 120)⟩,⟨⟨(R u96 (R u76 Z771 76) 96),Z3922,(R u96 (R u76 Z771 76) 96),(R u96 (R u76 Z771 76) 96)⟩,Z1534,Z2374,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3481,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z987,Z4042,Z987,Z987⟩,(R Z1770 u36 36),Z2580⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3675,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1164,Z4142,Z1164,Z1164⟩,(R u71 Z1991 71),(R Z2749 u113 113)⟩,⟨⟨Z616,Z3840,Z616,Z616⟩,(R u76 Z1409 76),(R u44 Z2226 44),(R u120 Z2907 120)⟩,⟨⟨(R u65 Z824 65),Z3940,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1566 96),Z2396,Z3276⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1035,Z4062,Z1035,Z1035⟩,(R u100 Z1841 100),(R Z2619 u59 59)⟩,⟨⟨Z440,Z3721,Z440,Z440⟩,⟨(R u57 Z1232 57),Z4165,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u120 (R u100 Z2043 100) 120),Z2786⟩,⟨⟨(R u70 Z668 70),Z3877,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1433,(R u125 Z2305 125),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z880,Z3965,Z880,Z880⟩,(R u96 Z1623 96),Z2421,(R u120 (R u96 Z3310 96) 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3574,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1077 6),Z4083,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1901 u69 69),(R u100 Z2676 100)⟩,⟨⟨(R Z495 u12 12),Z3774,(R Z495 u12 12),(R Z495 u12 12)⟩,Z1312,Z2117,Z2824⟩,⟨⟨(R u7 Z706 7),Z3898,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1499,Z2346,Z3172⟩,⟨⟨Z913,Z3985,Z913,Z913⟩,(R u1 Z1649 1),Z2463,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z953,Z4011,Z953,Z953⟩,Z1724,Z2511⟩,⟨⟨(R u71 Z309 71),Z3632,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1139 71),Z4129,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1952,Z2704⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3810,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,Z1377,(R u44 Z2179 44),(R u120 Z2890 120)⟩,⟨⟨(R u96 Z781 96),Z3926,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1549,Z2379,(R u125 Z3239 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3491,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1001,Z4047,Z1001,Z1001⟩,(R u100 Z1777 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z377 1),Z3696,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u120 Z1196 120),Z4147,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u71 Z1999 71),Z2760⟩,⟨⟨(R u6 Z638 6),Z3859,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 (R u76 Z1413 76) 96),Z2276,(R u120 Z2911 120)⟩,⟨⟨Z847,Z3947,Z847,Z847⟩,Z1571,Z2404,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3534,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1053 u69 69),Z4068,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R u100 Z1849 100) u108 108),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u76 Z451 76),Z3733,(R u76 Z451 76),(R u76 Z451 76)⟩,Z1270,(R u120 Z2051 120),(R u120 Z2793 120)⟩,⟨⟨(R u70 Z676 70),Z3881,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),Z2330,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z889,Z3969,Z889,Z889⟩,(R u96 Z1627 96),Z2430,Z3320⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3582,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),Z4088,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1914 6),(R u120 Z2680 120)⟩,⟨⟨(R u76 Z504 76),Z3780,(R u76 Z504 76),(R u76 Z504 76)⟩,(R (R Z1320 u89 89) u122 122),Z2124,(R u120 Z2834 120)⟩,⟨⟨(R u71 Z721 71),Z3905,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1508 96),Z2357,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z924,Z3993,Z924,Z924⟩,(R u1 Z1658 1),Z2476,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z4032,Z973,Z973⟩,(R u100 Z1733 100),Z2548⟩,⟨⟨(R u71 Z313 71),Z3642,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1968 7),Z2712⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,(R (R Z1400 u12 12) u32 32),(R Z2196 u59 59),(R u120 Z2897 120)⟩,⟨⟨(R u1 Z798 1),Z3930,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1555 u32 32),Z2383,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3505,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1013,Z4053,Z1013,Z1013⟩,Z1784,Z2594⟩,⟨⟨(R u1 Z386 1),Z3706,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4152,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u71 Z2004 71),Z2771⟩,⟨⟨(R u6 Z647 6),Z3863,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u76 Z1417 76),Z2283,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z858,Z3957,Z858,Z858⟩,(R u96 Z1615 96),Z2412,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3550,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1063 6),Z4072,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1860,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u76 Z459 76),Z3739,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1277,(R u57 Z2072 57),Z2804⟩,⟨⟨Z686,Z3885,Z686,Z686⟩,(R Z1454 u61 61),Z2334,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z896,Z3975,Z896,Z896⟩,(R u96 Z1634 96),Z2434,Z3327⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3593,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1102 70),Z4115,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1924 6),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z516,Z3786,Z516,Z516⟩,(R Z1344 u59 59),(R u44 Z2132 44),(R u120 Z2838 120)⟩,⟨⟨(R u71 Z729 71),Z3909,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2361,(R u125 Z3187 125)⟩,⟨⟨Z929,Z3997,Z929,Z929⟩,(R u65 Z1679 65),Z2485,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z4038,Z977,Z977⟩,Z1760,(R Z2565 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3661,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1155 71),Z4138,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1976 7),(R Z2722 u61 61)⟩,⟨⟨(R Z602 u5 5),Z3833,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1405,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u120 Z2901 120)⟩,⟨⟨(R u1 Z808 1),Z3936,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1562 96),Z2388,Z3264⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3510,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1027 u5 5),Z4057,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1826 100),Z2613⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3713,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u57 Z1225 57),Z4157,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z2034 u36 36) u56 56),(R u120 Z2780 120)⟩,⟨⟨Z656,Z3873,Z656,Z656⟩,(R u76 Z1421 76),(R Z2299 u61 61),(R u44 Z3071 44)⟩,⟨⟨Z872,Z3961,Z872,Z872⟩,(R u96 Z1619 96),Z2416,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3566,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1071 6),Z4079,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1875 u5 5),Z2656⟩,⟨⟨Z472,Z3757,Z472,Z472⟩,(R Z1292 u58 58),(R u57 Z2080 57),Z2819⟩,⟨⟨(R u7 Z700 7),Z3891,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,Z2339,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z902,Z3981,Z902,Z902⟩,(R u96 Z1638 96),(R u44 Z2441 44),Z3335⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3598,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1116 7),Z4120,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1938 70),(R u100 Z2689 100)⟩,⟨⟨(R u76 Z555 76),Z3792,(R u76 Z555 76),(R u76 Z555 76)⟩,(R Z1348 u59 59),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2844⟩,⟨⟨Z739,Z3918,Z739,Z739⟩,(R u96 Z1520 96),Z2368,(R Z3210 u122 122)⟩,⟨⟨Z937,Z4001,Z937,Z937⟩,Z1701,(R u57 Z2493 57),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z948,Z4006,Z948,Z948⟩,(R u100 Z1720 100),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z302 71),Z3611,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1127 7),Z4125,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1949 70),Z2700⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3805,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,(R Z1373 u123 123),(R u44 Z2172 44),(R u120 Z2887 120)⟩,⟨⟨(R u76 Z772 76),Z3923,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1545,Z2376,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3483,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z998,Z4043,Z998,Z998⟩,(R u100 Z1773 100),Z2583⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3677,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4144,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u71 Z1993 71),Z2753⟩,⟨⟨(R Z627 u69 69),Z3841,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1410,(R u44 Z2229 44),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z830 65),Z3942,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1567 96),Z2398,(R (R Z3288 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1037,Z4063,Z1037,Z1037⟩,(R (R u100 Z1846 100) u108 108),(R Z2620 u59 59)⟩,⟨⟨(R Z443 u12 12),Z3722,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u57 Z1234 57),Z4166,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u120 Z2045 120),(R u120 Z2790 120)⟩,⟨⟨(R u70 Z670 70),Z3878,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1439,(R u125 Z2318 125),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z882,Z3966,Z882,Z882⟩,(R u96 Z1624 96),Z2425,Z3317⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3575,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1079,Z4084,Z1079,Z1079⟩,Z1905,Z2677⟩,⟨⟨(R Z496 u12 12),Z3775,(R Z496 u12 12),(R Z496 u12 12)⟩,(R (R Z1317 u89 89) u122 122),(R u44 Z2119 44),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z714 71),Z3899,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,Z2348,Z3173⟩,⟨⟨Z916,Z3986,Z916,Z916⟩,(R u1 Z1653 1),Z2464,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z960,Z4012,Z960,Z960⟩,Z1727,Z2541⟩,⟨⟨(R u71 Z310 71),Z3633,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1142 71),Z4130,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1958,Z2706⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3816,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,Z1379,Z2181,(R u120 Z2891 120)⟩,⟨⟨(R u96 (R u76 Z784 76) 96),Z3927,(R u96 (R u76 Z784 76) 96),(R u96 (R u76 Z784 76) 96)⟩,Z1550,Z2380,(R u125 Z3240 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3498,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1002,Z4048,Z1002,Z1002⟩,(R u100 Z1778 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3697,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4148,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R u71 Z2000 71),Z2761⟩,⟨⟨(R u6 Z641 6),Z3860,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1414 96),Z2278,(R u57 Z2926 57)⟩,⟨⟨Z849,Z3948,Z849,Z849⟩,Z1572,Z2409,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3545,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1054 u69 69),Z4069,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R u100 Z1850 100) u108 108),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z453,Z3735,Z453,Z453⟩,Z1271,(R u120 (R u100 Z2054 100) 120),(R u120 Z2794 120)⟩,⟨⟨(R u70 Z677 70),Z3882,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),Z2331,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z892,Z3970,Z892,Z892⟩,(R u96 Z1628 96),Z2431,Z3321⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3585,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),Z4089,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1915 6),(R u100 Z2681 100)⟩,⟨⟨(R u76 Z506 76),Z3782,(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1321 u122 122),Z2126,(R u120 Z2835 120)⟩,⟨⟨(R u71 Z723 71),Z3906,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1509 96),Z2358,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z925,Z3994,Z925,Z925⟩,(R u1 Z1659 1),(R Z2482 u108 108),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,Z4033,Z974,Z974⟩,Z1736,Z2554⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3644,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1150 71),Z4134,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1971 7),Z2713⟩,⟨⟨Z596,Z3824,Z596,Z596⟩,(R u96 Z1402 96),Z2214,(R u120 Z2898 120)⟩,⟨⟨(R u1 Z802 1),Z3933,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1558 u32 32),Z2384,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3506,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,Z4054,Z1019,Z1019⟩,Z1786,Z2595⟩,⟨⟨(R u65 Z396 65),Z3707,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4153,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z2005,(R Z2776 u56 56)⟩,⟨⟨(R u6 Z650 6),Z3864,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 (R u76 Z1418 76) 96),Z2287,Z3052⟩,⟨⟨Z860,Z3958,Z860,Z860⟩,(R u96 Z1616 96),Z2413,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3551,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1065 6),Z4074,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1866,Z2647⟩,⟨⟨(R u76 Z460 76),Z3741,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1280,(R u57 Z2074 57),Z2806⟩,⟨⟨(R u7 Z694 7),Z3886,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1475 u89 89),Z2335,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z897,Z3976,Z897,Z897⟩,(R u96 Z1635 96),Z2435,Z3328⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3594,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1103 70),Z4116,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1925 6),(R u120 Z2686 120)⟩,⟨⟨Z519,Z3787,Z519,Z519⟩,(R Z1345 u59 59),(R Z2142 u58 58),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z730 71),Z3910,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2362,(R u125 Z3192 125)⟩,⟨⟨Z931,Z3998,Z931,Z931⟩,(R (R Z1687 u105 105) u113 113),(R Z2486 u108 108),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3470,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,Z4039,Z979,Z979⟩,Z1763,(R Z2566 u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3663,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1156 71),Z4139,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1977 7),(R Z2724 u61 61)⟩,⟨⟨Z610,Z3835,Z610,Z610⟩,(R u96 Z1406 96),(R (R Z2221 u108 108) u123 123),(R u120 Z2903 120)⟩,⟨⟨(R u1 Z811 1),Z3937,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1563 96),Z2390,Z3265⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3512,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1028 u5 5),Z4058,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1828 100),(R Z2615 u59 59)⟩,⟨⟨Z421,Z3716,Z421,Z421⟩,⟨(R u57 Z1226 57),Z4159,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z2038 100),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z661 70),Z3874,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R Z2300 u61 61),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z873,Z3962,Z873,Z873⟩,(R u96 Z1620 96),Z2418,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3568,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1073 6),Z4080,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1883,Z2662⟩,⟨⟨Z474,Z3762,Z474,Z474⟩,(R Z1293 u58 58),(R u57 Z2081 57),Z2820⟩,⟨⟨(R u7 Z701 7),Z3892,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,Z2341,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z903,Z3982,Z903,Z903⟩,(R u96 Z1639 96),Z2443,Z3337⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3602,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1118 7),Z4121,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1940 70),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u76 Z556 76),Z3795,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1365,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2845⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3919,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,(R u96 Z1522 96),Z2369,Z3211⟩,⟨⟨Z939,Z4002,Z939,Z939⟩,Z1710,(R u57 Z2496 57),Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457890 ok2457890)
