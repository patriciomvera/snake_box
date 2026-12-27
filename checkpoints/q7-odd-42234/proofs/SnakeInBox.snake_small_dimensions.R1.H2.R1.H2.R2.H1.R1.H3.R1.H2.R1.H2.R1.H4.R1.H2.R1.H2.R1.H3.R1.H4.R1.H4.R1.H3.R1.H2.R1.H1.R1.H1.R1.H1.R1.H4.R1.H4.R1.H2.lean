import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2474881 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 508967238012370992) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 10201735192) (lf 11208532131) (lf 11208532131)) (lf 4094074925) (lf 1117015867454570696)) (node (node (lf 385041) (lf 16980582641) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 131953475846196) (lf 128105521160359) (lf 128105521160359)) (lf 13624713411) (lf 140202833862815)) (node (node (lf 30238650327059) (lf 3244331) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879702695) (lf 136355548954736) (lf 11879702695) (lf 11879702695)) (lf 128107668906181) (lf 7047274569)) (node (node (lf 1946378261) (lf 10200743941) (lf 1946378261) (lf 1946378261)) (lf 104465954168998) (lf 16040714439) (lf 7584194637))) (node (node (node (lf 1089541) (lf 2072825) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 1835153) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429847708) (lf 121510733373595)) (node (node (lf 1695903) (lf 3260675) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 117660227125306) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 112163408068740) (lf 15101305041)) (node (node (lf 118209782210711) (lf 3309887) (lf 118209782210711) (lf 118209782210711)) (lf 7583703085) (lf 120410282221763) (lf 62129453998121)) (node (node (lf 12684861589) (lf 1835013) (lf 12684861589) (lf 12684861589)) (lf 3825639449) (lf 132506252353737) (lf 1957999))) (node (node (node (lf 1368199) (lf 8389492796) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 102264782405656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672799) (lf 12839492372788972978204)) (node (node (lf 1812127763) (lf 3244303) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 138551887888456) (lf 3020251173) (lf 3020251173)) (lf 113812943986883) (lf 7315677253)) (node (node (lf 101715631349911) (lf 3178845) (lf 101715631349911) (lf 101715631349911)) (lf 3691405331) (lf 6241755205) (lf 1925227)) (node (node (lf 10805829787) (lf 1187975) (lf 10805829787) (lf 10805829787)) (lf 1116994424628740264) (lf 6241689621) (lf 69826438291503))) (node (node (node (lf 630789) (lf 8523726942) (lf 630789) (lf 630789)) (node (lf 26940786663461) (lf 119858042454056) (lf 26940786663461) (lf 26940786663461)) (lf 4228325425) (lf 52232909938719)) (node (node (lf 1946361877) (lf 3178785) (lf 1946361877) (lf 1946361877)) (node (lf 15906218149) (lf 139652607492186) (lf 15906218149) (lf 15906218149)) (lf 44535120453701) (lf 468430992672604198)) (node (node (lf 10404368998033204142098) (lf 3211631) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685058197) (lf 6376005711) (lf 130857723322570)) (node (node (lf 123705863954585) (lf 14630838362) (lf 123705863954585) (lf 123705863954585)) (lf 103916399583387) (lf 122609976533143) (lf 140203773485263)))) (node (node (node (node (lf 548899) (lf 16175177961) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 12080783412) (lf 1351717) (lf 1351717)) (lf 8389107741) (lf 1794139)) (node (node (lf 647175) (lf 1144052860462170336) (lf 647175) (lf 647175)) (node (lf 128104447385737) (lf 102266795671606) (lf 128104447385737) (lf 128104447385737)) (lf 4899512387) (lf 140202699612367)) (node (node (lf 84022336846697872777953286) (lf 3178801) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 139654620758136) (lf 12819226795) (lf 12819226795)) (lf 8560226109437932765320) (lf 62129454243881)) (node (node (lf 6241394717) (lf 12080021509) (lf 6241394717) (lf 6241394717)) (lf 104465886920854) (lf 62127843434573) (lf 8389501005))) (node (node (node (lf 565253) (lf 2039929) (lf 565253) (lf 565253)) (node (lf 774711505958748292) (lf 15704662122) (lf 774711505958748292) (lf 774711505958748292)) (lf 4228341807) (lf 122060556427418)) (node (node (lf 139273) (lf 3178761) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 128655343566906) (lf 129204227498147) (lf 129204227498147)) (lf 56629748359235) (lf 15101206689)) (node (node (lf 1253401) (lf 3227975) (lf 1253401) (lf 1253401)) (lf 132503030849709) (lf 129206509461699) (lf 132506789404841)) (node (node (lf 1302559) (lf 15704342533) (lf 1302559) (lf 1302559)) (lf 3825541145) (lf 712787) (lf 62129856929839))) (node (node (node (lf 79790579942186610048679940) (lf 68726725247036) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100616656707747) (lf 15033630744) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866551) (lf 139103053766861)) (node (node (lf 5570256915) (lf 3178773) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 126458199326806) (lf 4094042157) (lf 4094042157)) (lf 127007486189767) (lf 7315726373)) (node (node (lf 119309428007061) (lf 3162463) (lf 119309428007061) (lf 119309428007061)) (lf 1482805) (lf 13758980293) (lf 59930565173291)) (node (node (lf 10671579287) (lf 11275395112) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 50583038361620) (lf 132507192090855))) (node (node (node (lf 9887797121271134814212) (lf 69826371108926) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786647049) (lf 131952670539816) (lf 26940786647049) (lf 26940786647049)) (lf 34088887451680) (lf 69825364418591)) (node (node (lf 86321931657363) (lf 3326241) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 16644833400) (lf 3288719403) (lf 3288719403)) (lf 468418346611163204) (lf 131407277777063)) (node (node (lf 120407194837147) (lf 3342703) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680295) (lf 7449731147) (lf 130857655943338)) (node (node (lf 1008894837821472912) (lf 15436144742) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 855787295844155546) (lf 999917878962077846) (lf 9372026984762366017742)))) (node (node (node (node (lf 1597573) (lf 16175145137) (lf 1597573) (lf 1597573)) (node (lf 3020202019) (lf 12483436602) (lf 3020202019) (lf 3020202019)) (lf 103916399665325) (lf 51133398278171)) (node (node (lf 9961593105864873607174) (lf 139654621692128) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 15033876534) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 565315) (lf 8265145767599913156766)) (node (node (lf 100615582834835) (lf 3162419) (lf 100615582834835) (lf 100615582834835)) (lf 16040583343) (lf 1663051) (lf 8121098345)) (node (node (lf 3394471143134332141588) (lf 12482723845) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 31339772813337) (lf 12396716465226540220432) (lf 132507057873101))) (node (node (node (lf 1613957) (lf 16712016089) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 4228309023) (lf 1810525)) (node (node (lf 1187977) (lf 3178765) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 139650460008506) (lf 129205167055019) (lf 129205167055019)) (lf 47834057990211) (lf 811075)) (node (node (lf 18143619768329) (lf 3195211) (lf 18143619768329) (lf 18143619768329)) (lf 1080961229026328720) (lf 1053955576194228418) (lf 136905372803273)) (node (node (lf 6375612447) (lf 16643981317) (lf 6375612447) (lf 6375612447)) (lf 101717107974313) (lf 6107619411) (lf 69826572574799))) (node (node (node (lf 6198790635083801870468) (lf 16980484317) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 136349643374616) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833759) (lf 1135030266232520908)) (node (node (lf 10403111059) (lf 3162391) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 138552827412566) (lf 7315365933) (lf 7315365933)) (lf 127008023044291) (lf 57181181870116)) (node (node (lf 7969822186296669536392) (lf 3318163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 29140480991253) (lf 14832771277) (lf 495455339820105770)) (node (node (lf 14966579351) (lf 12214919222) (lf 14966579351) (lf 14966579351)) (lf 2287666513556575436826) (lf 47834326425623) (lf 140203907735783))) (node (node (node (lf 1286277) (lf 140203773386943) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750325256) (lf 100067638165556) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1597507) (lf 123710025195735)) (node (node (lf 810733704834072708) (lf 3309861) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3154468903) (lf 131956831289446) (lf 3154468903) (lf 3154468903)) (lf 468418346611146760) (lf 130857454854310)) (node (node (lf 102815008776339) (lf 57349) (lf 102815008776339) (lf 102815008776339)) (lf 252231819058266134) (lf 14027448523) (lf 62129722712141)) (node (node (lf 2885984291) (lf 16107233392) (lf 2885984291) (lf 2885984291)) (lf 4094124085) (lf 123709622509721) (lf 9372026984762097385646)))) (node (node (node (node (lf 1335443) (lf 811091) (lf 1335443) (lf 1335443)) (node (lf 3557105701) (lf 14362484822) (lf 3557105701) (lf 3557105701)) (lf 139100906021021) (lf 414381199000682522)) (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (lf 630853) (lf 15101321433)) (node (node (lf 118209782161559) (lf 3309875) (lf 118209782161559) (lf 118209782161559)) (lf 62125695688745) (lf 12175328513094859710530) (lf 8121032745)) (node (node (lf 14832345243) (lf 14362001413) (lf 14832345243) (lf 14832345243)) (lf 8120639543) (lf 132506252353743) (lf 1135039063399416012))) (node (node (node (lf 319495) (lf 16711884985) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 17046839422) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705591) (lf 68725718605901)) (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 126457259802696) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98530627489893313900199942) (lf 6913024035)) (node (node (lf 252215324504653832) (lf 3178833) (lf 252215324504653832) (lf 252215324504653832)) (lf 3557187619) (lf 7315497035) (lf 1117024664621465800)) (node (node (lf 4228112407) (lf 17046683653) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 6107586579) (lf 61030076833839))) (node (node (node (lf 368657) (lf 16980484285) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 100066832859176) (lf 127005875364007) (lf 127005875364007)) (lf 1144019321196232862) (lf 1135030266232406172)) (node (node (lf 1677893651) (lf 3162395) (lf 1677893651) (lf 1677893651)) (node (lf 15906218155) (lf 128657491050586) (lf 15906218155) (lf 15906218155)) (lf 8486466154191170060422) (lf 61029808365639)) (node (node (lf 50031738724379) (lf 3244397) (lf 50031738724379) (lf 50031738724379)) (lf 252230719546621972) (lf 8707854109071898132676) (lf 131407546245323)) (node (node (lf 2214846489) (lf 13422878792) (lf 2214846489) (lf 2214846489)) (lf 270248416591036442) (lf 47834259308566) (lf 140203907735727))) (node (node (node (lf 1679517) (lf 17114833121) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 119858847760436) (lf 128104447402149) (lf 128104447402149)) (lf 5570617411) (lf 123710025162959)) (node (node (lf 47830433718291) (lf 3309863) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 131957099724906) (lf 7449468967) (lf 7449468967)) (lf 114912455614601) (lf 130857387475110)) (node (node (lf 837756402579759250) (lf 139269) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091735) (lf 13893198023) (lf 7315742765)) (node (node (lf 3422871587) (lf 16912539772) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 136904298930377) (lf 62129856716849))))) (node (node (node (node (node (lf 286725) (lf 508966138500743216) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 11274616849) (lf 11476967587) (lf 11476967587)) (lf 4094074909) (lf 1117015867454570648)) (node (node (lf 647185) (lf 16980582625) (lf 647185) (lf 647185)) (node (lf 97318121808009) (lf 136351522422836) (lf 97318121808009) (lf 97318121808009)) (lf 13624729795) (lf 122610245099727)) (node (node (lf 47830836371475) (lf 3260715) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819243183) (lf 138554572243056) (lf 12819243183) (lf 12819243183)) (lf 128106595131529) (lf 7047274537)) (node (node (lf 6241361947) (lf 10201636888) (lf 6241361947) (lf 6241361947)) (lf 104465954168982) (lf 16040845519) (lf 7584194605))) (node (node (node (lf 73733) (lf 2039989) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 15435874321) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022027194524) (lf 122610245001371)) (node (node (lf 1695919) (lf 3293443) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (lf 112163609419908) (lf 15101304993)) (node (node (lf 6715326495144419672198) (lf 3350935) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7583703081) (lf 129206375243971) (lf 66527500509225)) (node (node (lf 14832345237) (lf 1835141) (lf 14832345237) (lf 14832345237)) (lf 8120639541) (lf 8265082710607389065360) (lf 62129856929895))) (node (node (node (lf 1630343) (lf 8389361724) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 109961363914776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96114251522628260181950494) (lf 123709890977997)) (node (node (lf 3422740499) (lf 3260687) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 139651399532616) (lf 4094009387) (lf 4094009387)) (lf 118210990497987) (lf 7315677221)) (node (node (lf 101715094462601) (lf 3195229) (lf 101715094462601) (lf 101715094462601)) (lf 3959840803) (lf 7315497029) (lf 61030211084363)) (node (node (lf 10805829783) (lf 10200743943) (lf 10805829783) (lf 10805829783)) (lf 1116994424628740248) (lf 6174687300) (lf 110620845065368920025317422))) (node (node (node (lf 368669) (lf 8523726910) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 15033761832) (lf 22542605918217) (lf 22542605918217)) (lf 4228259873) (lf 69825364451407)) (node (node (lf 3556974613) (lf 3211553) (lf 3556974613) (lf 3556974613)) (node (lf 15906349229) (lf 15436873830) (lf 15906349229) (lf 15906349229)) (lf 44535120453641) (lf 495453140528185382)) (node (node (lf 10404369013426366930962) (lf 3244399) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12148056213) (lf 7449747535) (lf 130857723322538)) (node (node (lf 123705863938201) (lf 1835015) (lf 123705863938201) (lf 123705863938201)) (lf 105015911211163) (lf 122060287959238) (lf 140203773485231)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057856689) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 12214255633) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 52233044189267)) (node (node (lf 385055) (lf 139654890193136) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 109963377180726) (lf 128105521225897) (lf 128105521225897)) (lf 4899512387) (lf 140202699612319)) (node (node (lf 84023517438318590189256710) (lf 3211569) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 139654889193596) (lf 16040452267) (lf 16040452267)) (lf 8560262138234951729288) (lf 66527500755017)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 62127843434569) (lf 8389500973))) (node (node (node (lf 1122437) (lf 2040041) (lf 1122437) (lf 1122437)) (node (lf 810740302977712260) (lf 16107044881) (lf 810740302977712260) (lf 810740302977712260)) (lf 4228341791) (lf 999920078253801626)) (node (node (lf 270353) (lf 3211529) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 131953878499386) (lf 129205167038635) (lf 129205167038635)) (lf 47834058006599) (lf 8302034753247350751392)) (node (node (lf 18143619768341) (lf 3293511) (lf 18143619768341) (lf 18143619768341)) (lf 132503030849705) (lf 129207314800843) (lf 136904835915977)) (node (node (lf 2214846491) (lf 15704563818) (lf 2214846491) (lf 2214846491)) (lf 8120639529) (lf 745555) (lf 69826572574823))) (node (node (node (lf 79791760533807327459983364) (lf 2072813) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 126454038577176) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 139103053766813)) (node (node (lf 3025491222364862709779) (lf 3195157) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315267629) (lf 128657222615126) (lf 7315267629) (lf 7315267629)) (lf 127008023060679) (lf 7315431461)) (node (node (lf 6789122479188201341064) (lf 3211615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638579237) (lf 14832738507) (lf 61030076801099)) (node (node (lf 12819095707) (lf 12080021511) (lf 12819095707) (lf 12819095707)) (lf 34638710399027) (lf 6174572564) (lf 140203907735787))) (node (node (node (lf 1286289) (lf 17114718431) (lf 1286289) (lf 1286289)) (node (lf 57727649128457) (lf 136350717116456) (lf 57727649128457) (lf 57727649128457)) (lf 34088887386144) (lf 12913148743045081579550)) (node (node (lf 99516071190675) (lf 3178789) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 16913268860) (lf 3288719399) (lf 3288719399)) (lf 360328107062231048) (lf 128108608413863)) (node (node (lf 102814874558611) (lf 3252619) (lf 102814874558611) (lf 102814874558611)) (lf 30239992635415) (lf 6375989319) (lf 1941613)) (node (node (lf 1008894837687255184) (lf 15704342535) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 103366643761306) (lf 122060220711062) (lf 9372026984762366017710)))) (node (node (node (node (lf 1204359) (lf 132506789224625) (lf 1204359) (lf 1204359)) (node (lf 3557072931) (lf 13422362641) (lf 3557072931) (lf 3557072931)) (lf 103916399665309) (lf 423388948615282762)) (node (node (lf 1302673) (lf 138555110064352) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 126456051843126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5167980613) (lf 9371954918370892693662)) (node (node (lf 118207768879251) (lf 3195187) (lf 118207768879251) (lf 118207768879251)) (lf 8781505959783715651750) (lf 50033081278531) (lf 7584161865)) (node (node (lf 10805813403) (lf 12483338298) (lf 10805813403) (lf 10805813403)) (lf 66524279136309) (lf 12396716465226405969936) (lf 132507057873069))) (node (node (node (lf 1105927) (lf 16711884985) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 16912449553) (lf 30239321546787) (lf 30239321546787)) (lf 8523341879) (lf 6241869901)) (node (node (lf 1319057) (lf 3195149) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 117661166649416) (lf 129205167022243) (lf 129205167022243)) (lf 56630151012419) (lf 811043)) (node (node (lf 18143619751945) (lf 3244363) (lf 18143619751945) (lf 18143619751945)) (lf 1080961229026295952) (lf 1679437) (lf 136905372803241)) (node (node (lf 2080595991) (lf 16644087928) (lf 2080595991) (lf 2080595991)) (lf 101717107974297) (lf 5839151171) (lf 69826572574767))) (node (node (node (lf 7379382255801213173892) (lf 16980484285) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 138548666662936) (lf 100617059360931) (lf 100617059360931)) (lf 860289795624386718) (lf 1008927827197264028)) (node (node (lf 84672462880915) (lf 3211543) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686315) (lf 139652339056726) (lf 11879686315) (lf 11879686315)) (lf 127008023109831) (lf 59380205125668)) (node (node (lf 7969822190145161576584) (lf 3342687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661720085) (lf 14832738501) (lf 495455339819909162)) (node (node (lf 14966841503) (lf 12482723847) (lf 14966841503) (lf 14966841503)) (lf 279256166205636650) (lf 52232641372183) (lf 132507192058063))) (node (node (node (lf 1417349) (lf 140203706269886) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750308872) (lf 102266661453876) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4765294659) (lf 123710025195727)) (node (node (lf 810733705035423876) (lf 3162407) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4228243499) (lf 136354877866086) (lf 4228243499) (lf 4228243499)) (lf 128106595147973) (lf 1071984270166769830)) (node (node (lf 120407194820755) (lf 1105925) (lf 120407194820755) (lf 120407194820755)) (lf 279253966913847318) (lf 14027448519) (lf 62129722712109)) (node (node (lf 3422855203) (lf 16643981319) (lf 3422855203) (lf 3422855203)) (lf 4094124077) (lf 136903762043081) (lf 1974385)))) (node (node (node (node (lf 1597587) (lf 811059) (lf 1597587) (lf 1597587)) (node (lf 3557138469) (lf 14630469649) (lf 3557138469) (lf 3557138469)) (lf 851282596235411612) (lf 423388398255423514)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 138550679928886) (lf 58827831894059) (lf 58827831894059)) (lf 112713432342723) (lf 15101321425)) (node (node (lf 100615985488019) (lf 3195197) (lf 100615985488019) (lf 100615985488019)) (lf 7583703087) (lf 12175328519692063703115) (lf 7047028777)) (node (node (lf 10805813397) (lf 14362386518) (lf 10805813397) (lf 10805813397)) (lf 66524279136297) (lf 123709085556937) (lf 1135039063399415980))) (node (node (node (lf 581639) (lf 2072701) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 92369177608216) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705583) (lf 68725718605853)) (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 128656283091016) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 98531217785703672605851654) (lf 7181459523)) (node (node (lf 252219172996694024) (lf 3211601) (lf 252219172996694024) (lf 252219172996694024)) (lf 3557187603) (lf 5436448837) (lf 1117024664621465768)) (node (node (lf 6375596055) (lf 17046741118) (lf 6375596055) (lf 6375596055)) (lf 136901614297241) (lf 6241804357) (lf 69826438324303))) (node (node (node (lf 630801) (lf 16980353213) (lf 630801) (lf 630801)) (node (lf 6715398561535624495238) (lf 102265856147496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1144019320927797406) (lf 1826911)) (node (node (lf 1946329107) (lf 3195163) (lf 1946329107) (lf 1946329107)) (node (lf 11879686309) (lf 131956025983066) (lf 11879686309) (lf 11879686309)) (lf 8486466157489772093574) (lf 61029808136231)) (node (node (lf 50031738740763) (lf 3309933) (lf 50031738740763) (lf 50031738740763)) (lf 270245118056103956) (lf 1695823) (lf 131407546245291)) (node (node (lf 2214830105) (lf 14362001415) (lf 2214830105) (lf 2214830105)) (lf 279255615845777434) (lf 51682885550102) (lf 140203773485287))) (node (node (node (lf 1679533) (lf 17114800369) (lf 1679533) (lf 1679533)) (node (lf 101716705222823) (lf 15033860148) (lf 101716705222823) (lf 101716705222823)) (lf 6644392003) (lf 140202833862871)) (node (node (lf 30238650343447) (lf 3326247) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449600047) (lf 136355146301546) (lf 7449600047) (lf 7449600047)) (lf 128107668906183) (lf 1908841)) (node (node (lf 981871590655615122) (lf 1187845) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107859607) (lf 14966972619) (lf 68726792478797)) (node (node (lf 3422904355) (lf 17046683655) (lf 3422904355) (lf 3422904355)) (lf 68723570860085) (lf 123709622395033) (lf 508967238281003088))))) (node (node (node (node (node (lf 286739) (lf 16175194345) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 11275477032) (lf 11476983971) (lf 11476983971)) (lf 8389107765) (lf 1117012018962432152)) (node (node (lf 253959) (lf 16980517089) (lf 253959) (lf 253959)) (node (lf 128104984289445) (lf 138550545711156) (lf 128104984289445) (lf 128104984289445)) (lf 111063963566275) (lf 140202699612375)) (node (node (lf 47832446984211) (lf 3309867) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 139654083887216) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769540) (lf 66528037642343)) (node (node (lf 2214830101) (lf 11274616837) (lf 2214830101) (lf 2214830101)) (lf 101167352037526) (lf 8781650092566125297862) (lf 68727060930637))) (node (node (node (lf 172037) (lf 2072757) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 15436226662) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 122060556427466)) (node (node (lf 927837191354318982) (lf 3326211) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 15033909306) (lf 129204361732267) (lf 129204361732267)) (lf 1630279) (lf 15101272273)) (node (node (lf 7895918115861830975622) (lf 3162439) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 91882494582086001678942224) (lf 129207314784459) (lf 136905372803303)) (node (node (lf 14832607389) (lf 15435874309) (lf 14832607389) (lf 14832607389)) (lf 66524279119913) (lf 8855378520966094717072) (lf 69826572574827))) (node (node (node (lf 1122313) (lf 68726725247036) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 117657945423896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309487) (lf 139103322218715)) (node (node (lf 5570224147) (lf 3293455) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 119861129461846) (lf 7315234859) (lf 7315234859)) (lf 127007083520195) (lf 6644342821)) (node (node (lf 119309428007063) (lf 3277149) (lf 119309428007063) (lf 119309428007063)) (lf 3959840787) (lf 7315628109) (lf 61030211084331)) (node (node (lf 12819112095) (lf 10201653272) (lf 12819112095) (lf 12819112095)) (lf 1116994424628641944) (lf 6174687252) (lf 110621361578709332567638062))) (node (node (node (lf 630813) (lf 8523595838) (lf 630813) (lf 630813)) (node (lf 26940786663433) (lf 126455112319016) (lf 26940786663433) (lf 26940786663433)) (lf 4094042145) (lf 69825364451359)) (node (node (lf 3557007381) (lf 3244321) (lf 3557007381) (lf 3557007381)) (node (lf 8707709976289488486564) (lf 15705309290) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120437257) (lf 495452590436827174)) (node (node (lf 87421711769747) (lf 3285391) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163456660) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 725166411895472272) (lf 1835143) (lf 725166411895472272) (lf 725166411895472272)) (lf 104466222637226) (lf 122060287959190) (lf 140203773452495)))) (node (node (node (node (lf 1204357) (lf 16175177905) (lf 1204357) (lf 1204357)) (node (lf 2751766563) (lf 12215001142) (lf 2751766563) (lf 2751766563)) (lf 68723570810909) (lf 52233044189259)) (node (node (lf 647199) (lf 139654890193120) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 117659958689846) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5167947843) (lf 140202699579599)) (node (node (lf 84023517546408279781031942) (lf 3244337) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819226791) (lf 8560262142083443769480) (lf 66527500754985)) (node (node (lf 6241361941) (lf 12214255621) (lf 6241361941) (lf 6241361941)) (lf 3825655861) (lf 62127843418185) (lf 110016824881924623630434348))) (node (node (node (lf 1220741) (lf 2040025) (lf 1220741) (lf 1220741)) (node (lf 810742502000967812) (lf 16107315312) (lf 810742502000967812) (lf 810742502000967812)) (lf 8523341883) (lf 120960977551514)) (node (node (lf 401425) (lf 3227913) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 136351925076026) (lf 102816082649251) (lf 102816082649251)) (lf 56630151028807) (lf 843875)) (node (node (lf 13745439023113) (lf 3342663) (lf 13745439023113) (lf 13745439023113)) (lf 132503030833321) (lf 129207314768067) (lf 136904835915945)) (node (node (lf 2214846487) (lf 16107044869) (lf 2214846487) (lf 2214846487)) (lf 8120639513) (lf 680003) (lf 62129856897103))) (node (node (node (lf 79791760605864921497911300) (lf 2072797) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 128653061865496) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 139103322218701)) (node (node (lf 10134659219) (lf 3227925) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 131955757547606) (lf 4094009381) (lf 4094009381)) (lf 118211393151171) (lf 59380608024644)) (node (node (lf 7969714099905612644488) (lf 3244383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834789) (lf 15906480331) (lf 61030076801067)) (node (node (lf 14966579355) (lf 12080701492) (lf 14966579355) (lf 14966579355)) (lf 33539064487979) (lf 1761367) (lf 132507192090831))) (node (node (node (lf 1417361) (lf 17114718399) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750325284) (lf 138549740404776) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 34088618950688) (lf 12913288357382577569822)) (node (node (lf 99516339626131) (lf 3195173) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 17047486590) (lf 4228259887) (lf 4228259887)) (lf 468414498119122952) (lf 131407143297191)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913945638) (lf 7449731143) (lf 7584194667)) (node (node (lf 1335331) (lf 15704580202) (lf 1335331) (lf 1335331)) (lf 104466155389082) (lf 123709622509769) (lf 8855513644349823500462)))) (node (node (node (node (lf 1335431) (lf 16174948529) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 13422960712) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 3468402267056396386330)) (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 128655075131446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5167980613) (lf 9371950412022486253726)) (node (node (lf 100615985504407) (lf 3227955) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 58829979607107) (lf 7584161833)) (node (node (lf 10537361557) (lf 13422362629) (lf 10537361557) (lf 10537361557)) (lf 3825655849) (lf 123709085573321) (lf 139104127639757))) (node (node (node (lf 73735) (lf 16712016089) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 16912621692) (lf 56627600613411) (lf 56627600613411)) (lf 8523341871) (lf 8389369947)) (node (node (lf 1450129) (lf 3244301) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 119860189937736) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687883331) (lf 7181492323)) (node (node (lf 31337759285257) (lf 3293515) (lf 31337759285257) (lf 31337759285257)) (lf 3691421747) (lf 5167996997) (lf 132506789159081)) (node (node (lf 4228112411) (lf 16912449541) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 5839151123) (lf 69826438324327))) (node (node (node (lf 7379454313395251101828) (lf 16980353213) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 139648178307096) (lf 127005338427555) (lf 127005338427555)) (lf 1144019321196298414) (lf 1135030266232520860)) (node (node (lf 1220629) (lf 3227927) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 15034171482) (lf 11611234469) (lf 11611234469)) (lf 7896134315035445444742) (lf 59380607778852)) (node (node (lf 7969822190145161560200) (lf 3178861) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270246767524986916) (lf 15906480325) (lf 486447590205374506)) (node (node (lf 8191210140627843104918) (lf 12483354682) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636634) (lf 51682885648454) (lf 132507192058031))) (node (node (node (lf 1679493) (lf 17114833145) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 109963242962996) (lf 97318121824421) (lf 97318121824421)) (lf 5033730115) (lf 140202833862875)) (node (node (lf 1237015) (lf 3211559) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 138553901154406) (lf 7449468971) (lf 7449468971)) (lf 119311039013063) (lf 127558852591782)) (node (node (lf 120409073901723) (lf 1089543) (lf 120409073901723) (lf 120409073901723)) (lf 279253416822489110) (lf 14966989007) (lf 8389501035)) (node (node (lf 6644080675) (lf 16644104312) (lf 6644080675) (lf 6644080675)) (lf 4094124061) (lf 119311441666201) (lf 62129856946257)))) (node (node (node (node (lf 1597603) (lf 679987) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 14630920282) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1135011022429913260) (lf 122610379350219)) (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 139650191573046) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 918844288368394372) (lf 15101305049)) (node (node (lf 118208171532435) (lf 3277117) (lf 118208171532435) (lf 118208171532435)) (lf 3288703017) (lf 120410416455883) (lf 66528037642313)) (node (node (lf 12684894365) (lf 14630469637) (lf 12684894365) (lf 12684894365)) (lf 66524279136281) (lf 132505178579145) (lf 1135037413930401964))) (node (node (node (lf 1122439) (lf 68726792364093) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 98966247473176) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705567) (lf 8389369933)) (node (node (lf 1812111379) (lf 3162383) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 131954818023496) (lf 1417261) (lf 1417261)) (lf 98531217821735768226848774) (lf 7181459491)) (node (node (lf 252219172996677640) (lf 3244369) (lf 252219172996677640) (lf 252219172996677640)) (lf 3959873587) (lf 6241787981) (lf 1117020816129196200)) (node (node (lf 6375858207) (lf 1187847) (lf 6375858207) (lf 6375858207)) (lf 101716973658265) (lf 6241804309) (lf 69826438324271))) (node (node (node (lf 237573) (lf 2089087) (lf 237573) (lf 237573)) (node (lf 8486285992611741450374) (lf 109962437656616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4228358193) (lf 52232909938767)) (node (node (lf 3556941843) (lf 3244315) (lf 3556941843) (lf 3556941843)) (node (lf 12685025453) (lf 136354072559706) (lf 12685025453) (lf 12685025453)) (lf 8486466157489704943750) (lf 495453140528414790)) (node (node (lf 50031738707987) (lf 3342701) (lf 50031738707987) (lf 50031738707987)) (lf 270246767524872212) (lf 5436465227) (lf 130307900137643)) (node (node (lf 10625473221738958618640) (lf 14362402902) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105016045559979) (lf 122610110881943) (lf 131407411994831))) (node (node (node (lf 918828892453732484) (lf 17114800353) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824393) (lf 126455917625396) (lf 97318121824393) (lf 97318121824393)) (lf 3615931174303144902723) (lf 123710025162911)) (node (node (lf 47830836387863) (lf 3162411) (lf 47830836387863) (lf 47830836387863)) (node (lf 4058562945784431853606) (lf 138554169589866) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 119310502125705) (lf 7584161895)) (node (node (lf 1286173) (lf 1089553) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 16040714443) (lf 68726792478765)) (node (node (lf 6644129827) (lf 17046757502) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 136904298930329) (lf 508967238281003056))))) (node (node (node (node (node (lf 548883) (lf 132507191877809) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 12080021521) (lf 93469629776035) (lf 93469629776035)) (lf 8389107757) (lf 1117015867454455960)) (node (node (lf 385031) (lf 16712081633) (lf 385031) (lf 385031)) (node (lf 128105521160357) (lf 139650057355316) (lf 128105521160357) (lf 128105521160357)) (lf 1613893) (lf 122610245099679)) (node (node (lf 47832447049751) (lf 3326251) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 138555109113976) (lf 11745452199) (lf 11745452199)) (lf 7969930299079227113608) (lf 62129454243913)) (node (node (lf 4093911069) (lf 11275378728) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 1712209) (lf 68727060930605))) (node (node (node (lf 303109) (lf 16913465524) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 15704342545) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341815) (lf 999920078253801626)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 126456320278586) (lf 102815948431523) (lf 102815948431523)) (lf 47833655337027) (lf 15101272225)) (node (node (lf 7896026205551422750854) (lf 3211591) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 97318524526761) (lf 120410416439491) (lf 132506789404873)) (node (node (lf 8117414157133615939732) (lf 15436128358) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119897) (lf 8855446076609906966672) (lf 62129856929871))) (node (node (node (lf 40134926082057) (lf 68726725247036) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 119856968712216) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309471) (lf 123709890977949)) (node (node (lf 3422773267) (lf 3326223) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 15034138710) (lf 3288703013) (lf 3288703013)) (lf 118211393167559) (lf 7315726405)) (node (node (lf 119307817394325) (lf 3342685) (lf 119307817394325) (lf 119307817394325)) (lf 92484965266054652776169490) (lf 14027432139) (lf 59930565173323)) (node (node (lf 14966595743) (lf 11274616839) (lf 14966595743) (lf 14966595743)) (lf 1116994424494424216) (lf 5503483924) (lf 110621361574202983892762670))) (node (node (node (lf 630829) (lf 69826371108926) (lf 630829) (lf 630829)) (node (lf 57727649128487) (lf 128654135607336) (lf 57727649128487) (lf 57727649128487)) (lf 34088887451696) (lf 69825364418639)) (node (node (lf 83417800140907063963435012) (lf 3277089) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 16107962480) (lf 1433647) (lf 1433647)) (lf 57729796874249) (lf 131407277777095)) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 6375989323) (lf 129758144315562)) (node (node (lf 1008894837821505680) (lf 15435874311) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 104466222637210) (lf 118761685827734) (lf 140203773452463)))) (node (node (node (node (lf 1335429) (lf 16175145169) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 12482723857) (lf 29140078338083) (lf 29140078338083)) (lf 95509714816837451367415836) (lf 52233044189211)) (node (node (lf 647215) (lf 139654890127584) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 119858981978166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5167947843) (lf 140202699579551)) (node (node (lf 87421443301523) (lf 3309873) (lf 87421443301523) (lf 87421443301523)) (lf 16040452263) (lf 8560262142083443753096) (lf 57731273269289)) (node (node (lf 6241624093) (lf 12214902838) (lf 6241624093) (lf 6241624093)) (lf 31339772813353) (lf 12396576851988690042896) (lf 139104396091627))) (node (node (node (lf 1351813) (lf 2039993) (lf 1351813) (lf 1351813)) (node (lf 810742502202318980) (lf 16643981329) (lf 810742502202318980) (lf 810742502202318980)) (lf 4228309039) (lf 122060489179290)) (node (node (lf 663569) (lf 3326217) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 138550948364346) (lf 129204361715875) (lf 129204361715875)) (lf 56630687899719) (lf 876643)) (node (node (lf 31337759301653) (lf 3162443) (lf 31337759301653) (lf 31337759301653)) (lf 797232803100295312) (lf 981897982156300482) (lf 128108608430249)) (node (node (lf 4228128799) (lf 16107217008) (lf 4228128799) (lf 4228128799)) (lf 66524279021593) (lf 679955) (lf 62129856897071))) (node (node (node (lf 110512261243017) (lf 2072765) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 131951596797976) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833775) (lf 139103322218653)) (node (node (lf 10403094675) (lf 3277077) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 136353804124246) (lf 7315234853) (lf 7315234853)) (lf 127007486173379) (lf 59380608024612)) (node (node (lf 7969822190145161576596) (lf 3277151) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661834773) (lf 14027432133) (lf 495455339820105802)) (node (node (lf 12819095703) (lf 12214255623) (lf 12819095703) (lf 12819095703)) (lf 34638576115739) (lf 52232641470535) (lf 132507192090799))) (node (node (node (lf 1679505) (lf 17114587327) (lf 1679505) (lf 1679505)) (node (lf 3837174991453258285064) (lf 139649252048936) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 32989107322912) (lf 12913288357382309134366)) (node (node (lf 99516339658901) (lf 3227941) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 128658296356966) (lf 7449485359) (lf 7449485359)) (lf 468418346611163144) (lf 130857454854342)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913945622) (lf 7449862223) (lf 68727060930667)) (node (node (lf 2617548835) (lf 16107044871) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 136904298930391) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597575) (lf 8892402629997261095088) (lf 1597575) (lf 1597575)) (node (lf 3020234789) (lf 14362001425) (lf 3020234789) (lf 3020234789)) (lf 139100906021037) (lf 423388948615282714)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 131953610063926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 598085) (lf 15101321437)) (node (node (lf 118208171548823) (lf 3277107) (lf 118208171548823) (lf 118208171548823)) (lf 3288719401) (lf 12175256455500821782594) (lf 8121032777)) (node (node (lf 12684861595) (lf 13422862408) (lf 12684861595) (lf 12684861595)) (lf 3825655833) (lf 132505178595529) (lf 139104127639725))) (node (node (node (lf 188423) (lf 16712016057) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 17046683665) (lf 30239724216359) (lf 30239724216359)) (lf 8523341855) (lf 6241869853)) (node (node (lf 1712273) (lf 3260685) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 15034024008) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687948871) (lf 6913024067)) (node (node (lf 252219172996694036) (lf 3342667) (lf 252219172996694036) (lf 252219172996694036)) (lf 3959857203) (lf 6241755211) (lf 136904835670185)) (node (node (lf 6375596059) (lf 16912523388) (lf 6375596059) (lf 6375596059)) (lf 101717107875993) (lf 6107586627) (lf 61030076833871))) (node (node (node (lf 237585) (lf 16980484317) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 98967321215016) (lf 127005875298467) (lf 127005875298467)) (lf 1144019321196298398) (lf 1135028616763637916)) (node (node (lf 29138736029715) (lf 3277079) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 126458467762266) (lf 12684992683) (lf 12684992683)) (lf 8486430125394151096454) (lf 1892455)) (node (node (lf 1269787) (lf 3195245) (lf 1269787) (lf 1269787)) (lf 270246767524986900) (lf 15906611405) (lf 495454789460115498)) (node (node (lf 1318945) (lf 13422362631) (lf 1318945) (lf 1318945)) (lf 279256166205571098) (lf 51682885648406) (lf 140203907735759))) (node (node (node (lf 1417373) (lf 17114833137) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 117659824472116) (lf 92919941079177) (lf 92919941079177)) (lf 5033746499) (lf 123710025195679)) (node (node (lf 30238247673875) (lf 3227943) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243495) (lf 139653412798566) (lf 4228243495) (lf 4228243495)) (lf 128107132035271) (lf 1071984270166769830)) (node (node (lf 120409073868947) (lf 1106053) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091751) (lf 16040730831) (lf 7315742797)) (node (node (lf 2886000675) (lf 16912449543) (lf 2886000675) (lf 2886000675)) (lf 8389107771) (lf 136903762043033) (lf 62129856946225)))) (node (node (node (node (lf 873787397950718084) (lf 6577340466) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 1835025) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429913244) (lf 122610379350171)) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 109963645616186) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 109964384813188) (lf 123709890961569)) (node (node (lf 118209782145171) (lf 3162431) (lf 118209782145171) (lf 118209782145171)) (lf 62125695672361) (lf 129206509478091) (lf 66528037642281)) (node (node (lf 14832378013) (lf 14630821978) (lf 14832378013) (lf 14832378013)) (lf 3825639465) (lf 132506252353741) (lf 1135039063399170220))) (node (node (node (lf 1237127) (lf 8389492828) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672815) (lf 8389369885)) (node (node (lf 3422724115) (lf 3211535) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 136352864600136) (lf 3288703019) (lf 3288703019)) (lf 98531217821735768159698950) (lf 7047241765)) (node (node (lf 119307280507029) (lf 3342673) (lf 119307280507029) (lf 119307280507029)) (lf 3691405347) (lf 7315529805) (lf 1117024664621220008)) (node (node (lf 3468267126628559306774) (lf 1105937) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136901614182553) (lf 5570600981) (lf 69826438291535))) (node (node (node (lf 368645) (lf 69826438225983) (lf 368645) (lf 368645)) (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (lf 4228358177) (lf 69825364451415)) (node (node (lf 29139004497941) (lf 3277083) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 138553095848026) (lf 12684992677) (lf 12684992677)) (lf 1646665) (lf 495453140528414758)) (node (node (lf 10404224882845128286226) (lf 3162479) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685090997) (lf 5436465223) (lf 131407411765419)) (node (node (lf 88521357631641) (lf 14630469639) (lf 88521357631641) (lf 88521357631641)) (lf 105016045559963) (lf 119311441649815) (lf 131407411994799))) (node (node (node (lf 253969) (lf 17114734817) (lf 253969) (lf 253969)) (node (lf 128104984289447) (lf 128654940913716) (lf 128104984289447) (lf 128104984289447)) (lf 13356277955) (lf 140202833862863)) (node (node (lf 47832447000599) (lf 3195179) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702699) (lf 139653681234026) (lf 11879702699) (lf 11879702699)) (lf 128107132035269) (lf 8121032807)) (node (node (lf 2214830107) (lf 1187973) (lf 2214830107) (lf 2214830107)) (lf 855785096552431766) (lf 14966972615) (lf 8389533805)) (node (node (lf 3615787041520735256611) (lf 10200743953) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860061) (lf 136903761928345) (lf 508967238280806448))))))
set_option maxRecDepth 524288 in
private def p2474881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3126357876d0e221b3206fc1db01be04da5aac425071122664b788989137226c2488b5496972d2c0484c47859a31161638466920f12942ec48a7920e145c453893698870cd41b74c418eae1d4429c8516987f1ed45d84bbf81c62efa61ec3f108d1227e1d1833707e20d5244bc89f1472225c47bc8791441227e44b8825104228c461f8c3d144a1bfc51486af137a029c04a806d0f6a1b7c36e886110c608c417b856b037a1094219842d0122283450888c107120e041f2889f028a0adc47b83c703da097c1204c3d904228c461e8711188130f64128a09104228c41d18a290d5e02d40588c430412086461e8a05188a0a44394872f145a28543b68c2c988b025403682310496094415b8a0d06da109421383e51421310e35786cf0eda31065168885144130fe4278896987b0cd4506881d016a02c4104821906a228142e38251052230ee24b872f142930e639786ee986f09441c448b1916201a261acc1f141130ce14a8251141930c62d48c2f81c6171244bca21146a28a44168a31112e28642f68a150d5e1dd4616c7171835308e43f8a2c912f225c37d882d14621a646118a29146a02dc05a806f00da1e743888a2d10fe205c51c87a116ea2184288865f0c4a287244bc699184628a451a897b014e16a435787750d9a1b3c40f883f1082126416681f30c6a18fc50e80690c4a22c4288889716ea1d5447e83cd18570bd414e4c2990c610941f24c278eea306a44ac8971129309625785d4984701bc0358c218d3a196260fc4051085307607183569837125c3664c1981221f0c462895112cd24be4b6892e883f12042a484a0883b107c03b841c982f094414a4c158faa09543784bff89a62ffa609c4d118261bbc2f587d50fa604840524c13803a134437786f50faa096a608c5530941303e023813c981b18bc31285eb01a2192c0bc4c0b8bca13d42f54b538c962d4a604c4c90ddd301e39386f0980b196c5d04c03848e0a4a600c24907092ffe3e986ee97bf129437c4bdd84620db25ecc77513512ec62198862975708c41c24ba5978226625d0c43310c925e65cf89a4923725bc48d44eb8d6a1c14030c4af0db900065e08bb1136200041d38027004a0d6440e8baa80032ec44d8899901ea00044dc89a10cf621fc4d68061134a2ffc2f540618cf600a4011870517b217b45d0899480032ec44d883ad13122f7c4c6899901ea01844bc8029004a008c0008971027a06b408689a111a2235444b889f127223045d289a517b217b434c89950bd612942758baf17fe16425d7c56117b92e965d2842507120e0c11883b1175e26124a4c96d12912ffe0148023094a132c600899497bf2ec407d80f513620e744cc8029004a008c4d08bdf0bda1a644ca85c7171220745ff89b910fe17ac4d684a518031c742764bff92f225c4219886310ca0db42b7866b05f22ff64a988c78122229c4634bdf93322f644d04bb197be2ec25e1c3fb07a92ec64d08883136a2f0c5d84bfb82ee18ba5fcc81d0b8d2fde3df886097eb05dc1f64bf38f562fc635686dc97df12bc5f6c6ad0dc12fae35687ab0dfa1b7a5f4c2510de12f9e22483e697cb132c3774be384a22e8a5f0c30d01492f7e1d08bb097bb158c4304bdb8bda17925eccb89133a2f5e33885e497ab1eac4314bd3899617a2372c7b50dc923664b688d897a3074c22d4bcf90ca15bc43148bf8122058445f88db92de236a5e6c77f0dfa2e0a5e5c5d5179315b44304bc78f6221825e2c65f10c92f0e0138025080a0d725e0c029004a2efe2d485c6977b0fdc4214bbb8d0614ac3174bb98cb621825dbc4d10bd52ed61288384971300a40128b889767196c4324bb1904626225d7c70d004e008c1374bad8d0e17aa5d2c97912e22194431856f17492eae01480250b8d2ea61dc8384974f14b4317437f87620dfa5d2c7c101212e8e1d88384974313b425285ea973f1ab401480270da12e7634285ea973712b436e4b9992d623da5cbc3f107a52e5617c88629727009c0128358972312dc2ea856f0db92e3e26586f4925325ac4944b8d8b62197425b85d49717129436e4b898b56171a481c8df12ca240a5c3c33707f60d525c2c4970da12e0e35686ce970316ac40f4b7f85d20a725b8c58116e12df63f3858101492dee159876896f31abc3b6875096ef092c39686f496eb1abc3ba874e96e71dd45974b71862202925b7c52d0566007a5b6c6af0ead2dae3d18ae296d315343164b67820e04145904b659492038c53d4b63889a1a3c4394b6182ee18a25afc4a50b092d7624886cc96b703fc1b74b59892e170a5abc23b06d92d5644c800a967b002c10d8b3c96a7192403e4b5188321e525a7c7630ed20b8c2a6807c969b0c3410348b380d20774459896f11c52d2e45f8b4980d2226c4594b478f461b7a5a2c89701ba225644a800a968714b43b34b4181ca2cfe0058b3d80d222544b688b096771c443674b39925e25b449c47958f2e1e5403e4b378a562cd63448624966710e44314b318efe2cbe2028840965b15fc2f086929657132c2f14b29892e2ada593c4c1164b149c2424b23909a1892590c23d047e2c7e0058091113225bc45f4b1d917e024258dc4810ec12c661db8152962f04642f34b1584a21bd2589c3ab14b12c461cc83a314e12c3e5878af30dfa2c02587c6ff0e222bc2586c02d019e06540bc809300f9) (q (ReplayFast.packedGroup 6 0x136e02184da89af010c26b449f8062127a02ac03d00a9168e05b85a28b4f02dc2d345a5816e1692078c02d01e10cbe05a832e866702d419941e5816607920f4c0b303d1014601e805083d702cc0f54053807a014a5bfc2bf16fd2dc60218b70965b07445964123807e048a092c03f0249096e020825a824f00fc09340f3805a03ca198c0b5066108be017822e83cf02cc0f3425d80820972250c03109411276018849c894700c4251422d805e08b2114c02f045108ae017822a844f00bc1134d43805a350a681c5491a05107e018841e9b0f03fc1b9836f04622074483c9070ded36161108225056d360e40d833f043a1b3a6c0c2d3066135fe0d286591afb01ec2114d7b8a5618926bcc4d30df135de29587609aeb2f7437a4d738a561f743b04d71809e14326b7c4cb0bda14126b6c5ed0bc535ae21f88629ad3013c0aa4d6782ea0f9a6b2c2a30625358e0e683e69ac31e443c9807c9abf0aac1f248bd917a02426aec51f0ec1356e16c82b6995b12bc6564d5985f60be41b64d57831a0d5a45cc06912a222e26aac65f1aa716c42ea4d5190321b326a7c76f1081353625285e29a9708c407a8370913322640054d498c6218926a3c2ed05d60db26a2c2b107c9350e067819501e1350625286f29a7f080c1164d3d809e052a696c77f1a5934ee10283e49a73013c2ff81529a6f1e844394d35847a1ae436f4d338f6a2182698c2b307c934be34288729a5b0fbc4204d2b8efe2102694c5290909349e07a83868f370fb41f28197169d1e663cc807b0f3524964b689249a4b09441c04d238e2a31f2690c33d08720f5222bc2570711115622b809f08a9347e25785da9a3b110468dc66910c9346626a85730b02205a327c44716e11936326864f00f9345e2af85d49a2b074c22c4d138dfe1b82688c3f71551343e3568c1a9a1b0cf4685c42706d92f860208be09a130cdc19a8a889a0f073c2f54d058d5a1abc57748bd92da22f2681c4810a6134061cc836e99ff289467ec84d146a0d8c31885a90b86125c50a883f0efe28b4670c72719c1257e4b6895e99f7024408488c312ca235a67cc42510e533de19b835499eb11241c44cf3866a2d6a678c775107d339e3b5883e998b0c8c4014c898c622ef263fc0b7016212942578cc4989f1bf43664c3586c630d451280b7016201ac03788210cb221f451c869d1056221c51686fd17e612942578c7e986b01ac0378c351042196261acc4f016e02c44bf806f186a28542fc850d0a1e13142504c4f8e56285461ac3630c6230862d48b5886c70d8c51888211841308e191846c984328d41b18a310c62208c61a4b6f8d5a1c0c65343639432213451a8c2306c620a44468c230c6220fc42182d10ed60f3c644897f13821a742f285e3023e04645de8a0114222dbc26884cb003e28540f684970f12170c62785ca96df129451286ff144a1ab451c897f1382308436e87b514521d845b78762984328943d08bf086c728346118a39191201ac037863107320d8c32c869d0bca178c07a84cb086628541b7881d16b10d8e5068c23147210cc1b146578d6a1ed464b436386c603d4644806b00de30842f24363984628d44148c89012a024c318845b111a1a742f28a0d07322ef45088843183e0fbc504865706e6289405a80b3016208c411d8a05077a0a341b181549847339c516887719e2339c6114cf180d601bc32c4c6b803603446354cef940204645064ced8036134409185ea99d71ab4674c77f1835339e318884d19cb32d451a4cd9892e172a665c7ab17611d2e21288628caf024c4e0812301a20f9a329c0e319390f3e644806b00de18c450e8ccb0ca6195c442887910aa21445168a39079e28643a58863012e01bc3d58c95144a33642974ce384320d6264ac7a11929338605b80b50ed61dd440b87c91451337e12586f099bb1e844314ca5884a10b46524cdb890e170a1e7c65f0b620f3a3a5c4250e95336626885e28e97024c035842d14220f9c0bd80d10bc90f3e3a5861710ca055c21283cf1949332e34e8cca99af10b44314cd58fb6225a669c76d19a31abc3674ccf86de2d9c1b648c191820242666c4af0bb1332e035806f0ca530ce1d78c33140933263b7883e998f006c0bb8c6a998b141c50a4cc38c6220fa660c0f506dd32fe3188842997b0fec4214cbb87de210a65cc727196f1ab45124cb58efe20fa659c7f10ec132c61fb8a10995f1e8c656c6b50db932ae19a8354995308645c14ca784321b42652c3e71421328e3d0886099431eac4304c9f8ed61b3264ec8251411326e05b80b109961cac2f9850c9933038c1ac4c9784761b7a649c21906a91d2e309881f10c214443a587a1192532563d28c938ec228a2648c3f107a9323e2d48c24991b02cc058838b075a322e0a98a0099131a5c5104c87864609c2642c0f5190716a42eb4c8181fe175a63fc50d142931f619187fc98f716a42e14c798f4a218263bc4a50a1131d6212886498e71c5c5c24c718b521712619c0b501620e2c1ce8c3298df095c37c4c6d84ae1bd2635c5310c5d31a6298862c98cf1ed436e4c65867a0dba631c7b50dbd31863d086de98bf09842334495892a1b3262ec5b31129316e32d862498b303fc62bc42706dd31563ba884098a716b42d78b3e98a31abc3bb84990d99313e2d68c4d937a25ec05380d901c22cfa625c43306e5) (ReplayFast.packedGroup 6 0x27426f0c33d1bc139ce1b780f50bc9168e2a385a29ce3124c2784e6f9412004c00b801512d939b671384970f120834735cc530b8539a60dc81af0275399e35687030da1399600a89569cc700544cf4e618bb6175406281089cbf02ec2da85d69cbb1ed457947498e920a7a000c0250046000409c474d8e9a0a7a72dc5f71be12f2e3338bca9cb315b42ea4e578cce2fda722c8bd1c8a2c7272ac4991695394e54087ab14f9394653f87a51501393e070813c9c9b125c2764e4b8e4e2f92724ce3d0b85391e07080d91c8b22c424688989c87132c37c4e418d661ac444c4e3f8f6a2b9271ec5ad0b5e226271dc205056938e610c889e9c6f039406e88b1116a22544568235009609ba71ac5a915a538ce2138a9c9c630464717c5f50996179a716c25709a63842715c0a9015a09ca714c1570c51389e24b871b0b8620645c24e2585de0be41364e238b8a172c6fc8499116138860ab83d49c3f16bc06e85c4891b16b424685c29ba30dbc6ac8dd10215387606e85c69c37125c36a490382c2240c14f4e198d5e2b2a70bc2a90ec5385619b83f91c2703941ab4e11802e004c0204b2d87122cb437c4e0f808e09c2706c04709e1382e3578e098eee1d4267bc21919ed381e10c86d4917f0bd445f4e058af6340a701c6b10a3138063de88629bff18cc6e74dfd8f921bba6fdc3590b7f20642df86d09bf316b42d788949bef16e444e495d8f1a01a44ae4df588e612fa6f9ca2313ce2d2a6f8c1190bc91aee35d85b7103d37be11c8235163d37b61f883569bd70c8c2334de982320e0a6f3c21506a90916139827103de09126f2c92f1161378e191839f08cd378621c836e9bbf1ad440f4ddd887a10ec5a54ddb9142233a6ecc15d167d375e2a288b0943b287400b8013002a250a6eac337103d372e6e5815e9ba7124425d4dd191aa23026e7c4990b853736356881e9b931ac46e44dcb91b62c726e4c6b3163d371e1d583a314ad37166e2839b074a29c26e2ca57072629624f2c3f113c9370e19e836c9b830a943b24dbf8d1a1a3c00b4dbd884e0fdc2334dbb85661e6a6dccc5512e536de6db8a59075e28fa6dbc39d073628ea6dac775152936ce0e6817a9b630ebc02382729b5f1c645374dad86160c3c1034dab84aa1be26d4c2b31ac21d8a6d3cd610ec1369639386ee9b47010c01f85e69b4315fc26e4c638d6a318a6c6cd8d1b3f10b44324d959b2a36763ba8afe9b3734fc54b8c79152936663d1874e9b2f07340bc4d959b062bfa6c9cd051b231dd43664d8f87ee31526c6cba11511362e4b98d838d5e1b326c0c77f0eea2be269fc43910c9324e04f869297e7027404c869296d72014404876093fb074409249f996d62b9202ac0b100a927d603c817893e3010c02086f88ba31ab411d881f0dc217441b849ed8ec20b643cf42278406089a4f4c219170d279619b839f19252786213839508cd2776296848485b31d8416c8768844f0b5411349d9867a109c1ca8b5693a3085c5c149cd866a360a4e4c6fd17e5007e4d7801e938b266c4e849c1931e27324dbc9b7139126fe4d189c4933f26cc4e0497f937626fa4b9c9ab12e525be4cb896e92db262c4b6496b930625aa4b2c9a712c9255e4c3895692a3264c4a84943933e250a052c97f014924d64bf8934926325f4498403d805600f2019c9750065248e010892293ab00bc69f497785fe360202ac02b00a90146015805080a700ac029404b8152012a024c0a900910136054804c809700d40254049806a0122026c035009902964bb80a4802f005c0524015802a0292009c0130149007e4f8801e93a3277400f49cd93a2007a4e4c9f9003d27164f2801e938327d400f49bf93fa007a4b9c9ed003d25be4ec801e92db273400f496b938a007a4b2c9e9003d255e4e4801e92a3275400f494393c2007a49ac9c1003d24c64df801e8137026c00f40998132007a021c043003d0106020801e807b00f400f40338066007a491c973003d027604e801e807f00fc00f4069924601a2005c923001523a649188e891f7248c47d48af924622ba048c9510121228e4a888a29257254449a491f92a224aa45bc965116d22964b288a49143259445048c392d6230a44ec96b113923be4b588ee91ab25ac46a48cd92d62332456c96b115924464b78910923325bc4ab491792de250a48ac96f126123fe4b788fe91db25bc47648cb92de232a462c96d1189244e4b6891e91fb25b447e48f392da23ca468c96d11a10d1e48b83469223244c1a348c592220d1a461c915068d22ee48c83468123231404848b791860242034c8bb00d122d645a8068914b22dc034400b914a002a451c8a300152286450800a913b22740054d87873a361a687c7011a1d304e00b8c1296cf00dc5b34b2180722c8268cc0431a3133ae3838cea99db005c6764d898d5a344a06fc3a101bd13ae3d184ea8dcb1ad4372464f8086193a69cc3bf1a7132a63818ca896fb010c5be410b806e042a192c0ad0649077605581dc843b009c10e410d806e0432084c0370211090e01c8242848300e412042458072091225cc03b097112fe01d84be897b00ec25e44bb807612ea2c7c0af0b1d012e011804a8093008c0244591815e16422c9c0af0b250136011804c81cf00940734d3f85aa34fa6c0c0b51b0130460188c1089bb010c26e44d58086135226cc04309b1))) (q (ReplayFast.packedGroup 6 0x263c19a85a90d7e207a7b9c03100561cd47b946bf8426086c4c7838d04be16a41e1833512fa25d4018802b0022003c010800d0d8a1ab435886c30d7e171c4d380e501ba226444a88ab116201247cd84f112de1cbc287850b0b42129400f85d90baa3e443fd81bb0ade2c727eac02d005600340a881550386049a1e1c98f001a0044007838d066a0f0c7ee4f9f9e1222621e1c98f13460f0c2198f9e8787263c19a80e3071a0044007800d1faa268c7f083590432261c1098fe3080610041a48129078625f44ba802b004200bc1b7836d01ea03fc07b8231138a0a4c14686fb062a11b40988fe9128616ac3198f4b0b8d3fa63388bd70bd617b42528e4d132d3f9e4be89751fcb21945e78bfc9fc70cd460e4fe18022003c00680e31fc2250c2d585c49fc3268c006800f0022263c1c683351fb626dc32280e3025217142d489c50ce218a47888cd912de17b45eb4fdf90ee26ea7eec9b71fb7101460e4fd59faa268a7ecc4331faf21f44dd4fd581c6263c19a838d06ae0044007800d080a3f4e44189b69fa31dfc4244fcf9c7a2c727e6c7a516f13f2e008800f001a26ac6c5c7751b153f2610a8b489f8f0fbc65f4fc58f7622f27e1c8a901c6012a7e0c5790df11106220836f1f7f06ec4324fbd8a8220fa7ddc0bd02bd3ee61f28307056d102e2058eb89f6f00c401585a10bda143a48ec8a512393dee2d58f7a9f6b1e247d9c63d107d3ec62b48faf88ea145a7d6c2b101493ea60ba8fa90c5d3eae0ba86289f531d7c1f64fa7809a04e27d2c38b05193dae07a81191ed53e8e3d8866710d13e860238996830f11b40c384669f3f21e44dd4f9d863635644004f9b8a7614f463d4f999f2a11a47cbc189030a31c27cac18f031631c27c9c5f50bc93e4618d8d590ff93e3e3338bc69f1b0fdc4204f8b87f621027c4c21b08020d527c3c2cf16953e1621f8d5910c53e0e15887629f0310cc1b64f7f8a1225ba7bacf75107d3df640c897d12ea008431e863f0b761b34368878b041a314a7bdc81f1ef31b142e34f778f92392a7bac81f0d82170a7b9c5a10a1d3dc626589a69edf1c6410c86ce9edb075c0a54f6b9906266a7b4c7d90fae02927b3cdf911d608727b2c6f106020cba7b1c6b10d6622527b0c073005600bc149829706020cc27afc32304d93d763d587fc9eb720642e34f598d621acc59f49e1864627827abc63d167d3d562578cae9ea71b8407e8dee9ea31dfc00f4f4f81ca3d3624c8f4b89222cfa7a4c5a919013d1e0e584529e8b071c0f34f438f16101c4244cd1843633427a0c07900ee1e7279fc4b5096e2c7a22fc45f026d3cf607185c69e7711fc26e4f3981fe295279bc21914dd3cd61f382d707d93cce17881f705393cc6191871f10013cbe20481db08dd3cb61b78f0b086222f2795c841107e1024203853d1d953ca63678f2790360d52792c44907c93c8e5108015002626fa790c6290c5e06942a5807c967b084c59e4f1f88163c763c588409e331acc19c881e89c31ab437e87ab09c21b7278bc03b1e3113863d588610ad6138401d88631e2e06f437e86ad0efe3b5c3fd88bd12721b342b58f1b8a76163a78ccb491e1d13863d586fd0d5a1dfc3fd84e10d993c5e17b8bea9e2b0fec1ab4f138d1a1f944394f118392048a787c56b1e1b06f458e4f0b86de0bdc1b84f098b66129c2ec4f0784a20ee41494f0581ae0cec1ab4b478d6a2d1a781c015002e00fa780c66317ed33de1d28cf69dff1f243784efd815e02a42788a129df7198c4304ef98b56185a77bc88515bd38e671c8ef314d210b443289c7130a280c1fd8337197a3aec31e863f16920f5476a8bcf036e2c7277ac1f105820a7a779ceef1c713bc607181389ddf0e7c4f44eed8efe200a74bc77f0ff538e67448e391d2e220c5364eeb8636119a774c3a118393b9e279847f09393b9638a8ee097fb2ff43354e979c723a244418e9716053b8e241857909a93b8610c8cd29dbf218463c87ab15dd38e671c8a03138e29ac534842d10ca3b544318bcf0f4a39f61f88337113e0f4c1ea8213043606dc73e4edd9272163a76dc67d0cf2384276cc035007208641374ed7815e02b44004ed588763b4e3d988629da308647154ecf892613a2766c03b006e1762765c58f1d9301a449f4b45968a22c2763c4990f02381a762c76d0d993b0e45b8b1d129e19ac2d58b491d83124c31985c29c730e7c71c842d1d7f0fc46f54e399c722c02595c5ed16553a267448a7a9d7b1b7440c85d49d770ff475cc78710813ade17782f904e13ad613184ec9d6717d46f84eb18d7208d436f4eaf8902152424e4ead915a22d2755c42908562c7a754c5ab0b853a9e05d810a9d13279453147499d1207720fec1fd0e913a962d985d4863f0c7c3c387fc9d471e2c5a44ea18b52175274fc72b17c93a764328863179e385445f4e9b8ec221443124e998be62caa74bc42d1d2b0fc46f14e93817a0f6a745ce8b0c493a4647e829e8a6f185c29b861a9d1f08c45ef4e8d808e13b2745c1cd0c593a2645b88e69d0f096437c4e8584a60e026fac04709de37d42784e838476370a740c007097d0fe619b83f89aaf1acc3588545167d22fe19b835707aa0f4c06e81b7117d0fe61fc8d569cff15145a44e7d963a23fc14f4ded874e038c6f64e7b85321d8a73cc3fd10820b141e94e77887a10ec58e4e758f16) (q (ReplayFast.packedGroup 6 0x16a464080ff06de176440d856b0e221dfc65a88411e561b3440185c108ca04da807c00d001e004480389b70efe400c4cf898f1b723ffc4be897500424024616881b0d661ac44208cb506de1024203863d01762cfa804c77f1eb5401e1059005904a262a7adc4971eb630b27b9c825136d36e6008800f001a400c4cf820b131620944db8db9200a007c388877f1ee6268a6dccdb9135e40164c78433137621fc4d14db98022003c006898f0416262c2138951104a26dc21989bb084a36e47ecd00513453d2e4d1898f201226ec219800d001e0044105898b1fb220944db8823133e219432d8f4b135e401c8078842a00f003400780110416262c4c78825136e0cfc1a0881d103625f44ba80210812101c808883d200d40464be8975006200ac008800f0042003441f8c2d0c6218d431e896f128622d42d085070c4a22742528511092211f27a5c011001e0034105898b1046267c4c78fd9104a26dc19f8341103625f44ba8021196a1dfc388900f0c7e18f436684071e95403e006800f0022082c4c5898f104a26dc31e863f201226ec2198fff12fa25d4010884110c62f3c432846908ce0bbc0d882cb16954026006800f0022082c4c5898f1fb220944db9009134618f431f833f0682206c4be89750042208c4cf900f080e20f445a88ef113a124436686d30e320872807c00d001e0044105898b104a26dc420877f1ce140364b5900b81fe0dca804c98f1fb20cfc1a0881d12fa25d40108843107e102420390078f1222d444e8fe38922170a7ecc9a3131e3f8c21989bb001a0044007842712a210947ec899f10f221fc4db801f0efe1c447b98c55200a25ca7b9c00d0022003c4c7842712a210cc4dd842500e20fbc22e83e70ffa1e847b98872a00b0044007800d200a3f4443986310c6a1f843f189431f560292802c011001e003433a900112853f667ec898e9fc73f8c7ffc20b1316263c1cc8ffe9c9325f44ba80210dc21b7c2b68b1d1692126473386cd041a151472450038416208c4c550018c6a210a7ffc82313653f8e4d1820b131600340078011104a26dc4c7836f01ea0db44be8975005a00840178fff08d211b41f78409080e3f8c1b2900112862f5c4cd80ff020a260c1de8957046609847a68d56a00316ac31a8f749fff03d4016802b0022003c00681d7029a25ac07f812b138a3ff45eb89429ffb16ac31a85c49ff71b6c2ea48399072052a6f3c4011bcd3fe622583e4988b100462283549fef093c37b40cb81ba032a7fac3ef07cd3fce3e588929fe31ca43784fdd871a315a7c3c2b107d939ce24b85c6998315ac36e420b8416268a1e1c335071a0dba105c07300e20d2473984231fe226ec0068011001e082c4e2867b0786260c7c38cc1131e01cc008800f001a1094213895107ca3f744394f878be200b401581e1022e0532660c98f066a0e34006800f002239cc4db83c31306082c4e28cc1080a17c4016802b1f0d3fc6006800f002239cc4db84050786260c10589c50be2263c19a838d005a00ac219836f01ea3e1a739c98f10f226ec602898f10f226ec21983c313060034008800f041627142f88335071a39ca7f7c3070ec53f5e5cc824291cb0c4422d420b841623947eb4fc98562112c1f64f738cea36ca472c011001e00341e18983041617f41a4807300e223944db84230786260c4c78433080a0e34016802b1ee63e1e0a681d708d1351e31a8c1e91cb220c10546bf846e0db2107c40508cd082e4c783c313060cd41c68011001e00344cf86bf0bf6265c7c389bb1f92384c7f6820f085e351c23681dd11c62394456820a9fdb0cd41c686a78862041c1b7420f8022003c006899f0786260c35f85fb1f0e26ec7e489970b520d244be8975005a00ac10788ab163a12ac2ea85d90ac203d4277804904be0f04353814a841f263c1c683350022003c006899f0786260c35f85fb1f0e26ec7e48e13132e16a44be89750042082c45488ad117a12ac2ea85d90ac204142748493091222d444c8401041e0d52709c4031c25082e008800f001a082c2028feb90f226da7e4c9970e3a39c643f89ae84170d5c1aa80dd12fa25d40108fc91132082c10780491ce13f264be80210912129c63d84e909da14f47e480489fc70c54118802b005e1bec1338291130d3f8633384ab0ba93e1e006800f0022263c4cf838d08663e6419a836f020e3e1c4db810501ea0f0c4c186bf0bf6265c2d48349005a00ac353814b0782097c442801f0e223e8c7f0849706363e442e384670f060d4c6ab4f87931e10cc19a838d12fa25d4010840510c62cbc60f8355179e356431e8f869fc33e644be897500422c7445e88a911c201240ee8469080239c65a48f9b1ce130f61c6842718793f7618580a50fc20ada7eac7a510c53dce4c785cd066a0e34008800f001a03d409381c906de073c21383e712a11afe1a483c3130617347ea83c10022003c006899f1fba263c19a838d12fa25d401086bf06aa0d6444f8401080603746ab8499092222e445a8905113a1acc3678f731f3b125c4cb4f738d66263c19a838d00e600ac008800f001a00bc7b9801f0eda3f842c38f9d054207fc118823d134e1cbc3788291060a0cc27f0c03100560044007800d0a0e143c252872f12ca08f46c44d5792fa25d40108c7b0daa355c3684fdd8022003c00687110e2e26bc7b9896e8d7f) (ReplayFast.packedGroup 6 0x26dc62a897300e201cc21083c920b225bc37d905104160d9c4be8011001e0084006884110861dfc3c586c30d9618fc4d788b10e6a41544ab8f7d0b8d416637d83ef20a20f24105836712fa25d4008800f0042003424b88410ed61dfc36189af108618c431a863f1346250c3c588b120aa171c7be85a91bf2261c4e281ef0e5219c44b286290dbe0f8482bc7a10ec541562de881f017e07cc46250518f1218f44244fd9915e0044007800d0df625d40108fd9135e3f0c4c387350e52265c4b284970d5a1b345c282cf0426412c06e80e301ca414429f8545091a13c444a905391520122828c97d12ea00845a488b111562254024904f895213b2825c97d12ea00842e385cb103a37e42a290499c2622c27e1c6fb12fa25d4008800f0042003410c903112de1c9c4b28ca91cce1264248903706760ce444a889d1c6e0d742008403116938de2488499043225f44ba802101c63f0c71b82cb04e540de10c897d12ea00841ac8de701c638da818c21912fa25d40108497170a389c703881910361acc35885450b8e384c6f38b449fb322bc008800f001a3f4c37d820b0fe63f644ab873b04320c8c77089e504da25cc4a882310702111c22280a50fba40da7ecc7f3115e0044007800d1fa61bec105903112ca1ce48248fd920960e02826c5fb0a0d412e356820b001a08c412686df17d61e844dd88730cb607447b580a50d1a27f2824c011001a003c3f9903112ca082c039802d005600bc2129023051a08c41be8beb137611244c9833707e23074234898303ae34f2818c20b00e600ac01790309fa70044007800d13463f4c4d1800f001a0044411896d110e2cc400f5047903a30ba822c4371695410e2248950a08321dc4d7503f84160e0c07a811913363c1e2d48ccc915f003c0068011071622bc4d9882312da082c038802d005600bc81f839f0742261c4c18f0705260df40a58151038a17f40f3503f801e003400888af1366208c4b6903f073e255a81fc20b115e26cc1c5838107063c1c1268f61001e0034008882312da082c1d08983104204544db80a5165e307c3b587750c6a25cc4a1903d8a5640ce3e687609e0f0044006800f1e0e25943998737003e265c6758821136d3c1e105802b005e1cb478348af915e268a7d6d0291f593f661c1820a9eff16a440f48af8022003c0068fd9135e40cc4b286ad0dfe26bc1c5802d0022003c006802f07460eac1d6898b130e260c4128365136e0fbc7bf8735132e30b424b878920761b7427484ed0ac6164402488af127d40ee1058011001e003425284af138a40e608c85f10bcd3dfe356820b006200ac008800f001a00bc14b8293062a0cac11886e1094a3db41c18119022a266c05284af0b323dfa7b6c20b005a00ac212837d1eda11aa819c38b041600ac01783ab130e1ca412882929fb31fcc7ec9033134d40de10583850df203d425284d3133640d62d485d8a0670e2c1058073005600bc1d5898720630944692902305193f661c5820b00e601c40168011001e003401783a3131620941b289b707de108462a84e112e626ec2248fd89a5b34b44db502f8a56210c42086310ed640b6312902b8b061d82814c7e10d1221ca813c1af03622192812c37d0bd5408e1818330a03f2014439501d8912171a80bc1190be22f5a80ac44910e540363b58b2ea00f113c22880a4a0070c3412e4fff8f4631f27a5c7a519ad391619d881e9baf09741c44db9965e26da62fc3490022003c00689571052082c1188c77084a317a63bc20b07020e2408c83c698bf11244c983f118be227a4c7c2f705d6119a105c011001e003480389af1b72263c7ff820b131600ac0178c7708ce0c54801896f2046266c6eb8735202e0a5c11883bd2019375e7ff8db90022003c0068f4b18ee11a4801896f2046266c80f8467202a0b2c4ab8317203a375c4c185fb1345375e2d48db9131e3ffc4be8975004203fc0ec8c8106e617642b58233117a375c72250239e9640862f689a2a03f36e44c78011001e00347a58fff06820dbc07b8105130617d44e2501d8022003c0068f4b1ffe36e47cc89a30bda271280dc341203316bc40f501598ee405280bc02b005e1cd4148500398ee400c80ac011001e0034105898b201f21047b950038022003c0069003133e1c5c7ff8db9131e31dc2348467041625f44ba80210596403c0c48545116a22c4477901506e60db40d6881b06820cfc44e848b0da20874134831709e213b42af88bca02b25f4807854500423ffc6dc8011001e0034801899f18ee119c165846903122d2449d890b0e2e401c175832504ca125c809c4f1202313b42af8590a01f31dc008800f001a082c4c588431ee531de4c78011001e0034801899f1ffe36e4105898b12fa25d40108825136e1024203900f107a1e244588c770e2e125c2e585c3103a16fc6fc81ef06d931de006800f00220fbc4b78c771345403e006800f0022082c4c58825136e20fc006800f0022082c4c583ef104a26dc2038409131e400c4cf8fff1b7225f44ba80210c7a268c45a8c77132e3d6c616881b0d661ac41b780bb113931de105898b005a00bc006800f00220d9480389af131e400c7a58031005617b42fd85a1133625ac1e285a901fe1cd463b85d8a00f36e44c78011001e0034801899f1e963ffc4be80211346401c4db900f12de17b42fd899b12d6)))) (q (q (ReplayFast.packedGroup 6 0x25ac4ab87030d5a1b5c4be802101ea0de41bd81211bae40dc4cb8497170a011c6168e0d059e04e43c4905901c23b2281bc6ad0022003c00685ed1f6e178c25284c71022319c0528313056225ca71bc543092238dc3529036a01f003c006801112da255c4b58fe781c63f0e10c8ca91cce0d741ac82d10806418a6ebcdd700e6003c7e180a30f9a160415b85e30bd60f940a2883306be0f1a7e1c07300e2004403a80a50f9e0c2c29883e50c4a216c1af84229ed3144c4c9820b0022003c00689570dae11243428dd710e61e847b4801f13460044007800d10f226dc3bf8d229327144c304820b0b9a0044007800d12ae00b44578993201e262c1d9896b1fce3f0c4dd4fe79fbe10b466b84690f8207647f34fc38022003c006802d0416255c289900f13160ecc4b5870300e21a147e189a30bda265c0238fe9024205e434e8628a01f27944c94fc384161ab434285e30bca12941bc8d370db9144e7e189930a263f7e1f890671315144e008800f001a255c7e18993201e22bc4f2898b0a261e0c3c582cb135e26dc233842d1fbd144e008800f001a255c4a18fc320b6264c80787030dae00b4457820b12fa25d4018802b00420ed41d9899f12d6399c10685ab0b8e170c07080d90a8a2d2445889a3112a413c4b785ed0a261294283850b0b421cea289c6ad12fa25d46c4847d047209842898b1d0856119a827c047209d416e4c986ad13ca262c82d83431701416e4c9820b0d5a00b4008800f001a0ecc82d896aa01f32a44c5900f20cf0044007800d07ee3dca807c011001e0034807505b92fa25d401085ab0932124440f8345113a22d431b81590323076c07081909feb22144db4fc3801a0044007894312ae1c0c10580731fea10942249031088a26ec2ad832f20b625b410c8b830ed6003c006801112da255c4578bd5135e218c3d089a30b323f0c40b505b92fa25d4008800f0042003441289b710ca218c33287c1163a22f482d878b0f1222c4832c40920bb18ec421505b8e061ab44be802110822744366883f081215045a44ff5801a01c436b8dd702f60044007905b1fea25b282dc00d0022003c4a18825136e416c1f34ff58022003c0068957005a22bc1058349043241741dd896b01c63fd41ae506392fa00842a1906189221a94458505d8dae003c63b825d060e0fb282dc3ef2001375e105800f013e04846eb50518cca219281fc121071140be07e80f91e7d401e270801e9fdf09741878fee9fb318d42e14fd38b624142671c21919c6206c5c24f718f6a218a7b6c5871ec30c5440b4d2d89161ac436846a592ea008419d8339112900b60168011001e0034017902f003e1a944cb8f6d13160d944128d2c8d4b0044007800d1fa6267c7ec902f1ec2255c1058f71137640fc4cd85a90d4a12942ec905b01ea269c1c184c9200d1a96008800f001a007c1918711006200ac03a85090a16161c4018f310ed61db43d0897320ba1a942d3505d841601cc00780a30aea15c4439876508920ad281fc031005640fc810d0210a1540fe1058011001e003425284c70996401c4b28381046236227b8c011001e00347e9899f1fb240bc00f8f6112ae4174252903f13923dc44e2505d806200ac28485871e621e843d586ef134d40fe2d48011001e0034817801f041612944e485d9134e03d426483832062418a817d02f1326003c006801120c225b41f88337115e082c7b6896f207e418c1c1838113ca0d5c4c380e3049a41744c150639326003c006801120c225b41f88fd91fa6267c457802b005e109467b8987052e0c542335007a00e082a830c07300e200b40178365104a108281fcfd90022003c0068fd3133e00c401585970a12129426384c9133625942d4905aa05f3f640168011001e0034017902f06ca25b483089c51eda25bc7db89a2a063082c223844501493db67ec8011001e00347e9899f115e082c015802f0e2e125c81889870526094414b8965062a1ab46168b850426086c82580e306a6260c7b6903ea0c340bc007800d002200bc016836512da3f647e9899f115e082c01585a920c2265c38b9031130e0a4c1288965095e416a830c011001e00347e9899f0b523f641059061094a176482d80f5134e0e0c1c282590992111c0525061806200ac284905f8b42268a82dc20b0bb2362407a8baaa05f40bc44289a2a0a3197c2eb502f87de0044007800d136e40bc81dc8410eea26aa817c011001a003c1f789b7207625bc7ec820b006200ac420876b108618d44d189430b423edc81785091336129426e85a90bb21f2407a876307ba0e0a81dc7f31fb20044007800d1fa6267c105897d005600840178717092e4144420878b108618c431a863f1346250c034887f205e24fc4dd905909e213a42528dfd12ca12bc81d89c512d619c402386290bd6261c0e48293049a029282ccbaf0b213f66008800f001a082c4be897500e601c40168021005e1bec7ec898b06ca20941f78421136e31544b9905120b22104421876b0efe1e2c31a863f135e268c4a188b1205e21fc4dd905b132e125c5c288190d661ac435685c7112a269c06c87c913061d8c1ee82b10706417608a80a4a0b71bec4be8011001e008400687350e4e2594356905b0ec61e8443186dd10c210d478b505b8416003c1ee82b104ba0e0282cc011001e0034017802d1fb2262c1b283ef104a) (q (ReplayFast.packedGroup 6 0x3b8413689730462317c3ed86f90712266c43984a501ea196c2ed402b805e262c4128dd70022003c006802d041600bc4c583b5133e0ec44ab87190a26269c4be8975006200ac01089b7132e10246d88e6d12de39c47be863d1ace268c5a488b113563f2c49d86af0922164c3678cc5041a26bc44a87270b423edc284899b094a3922738cdb1001a003c008883f136d359e008800d001e39b44b78db1005e262c4cb83ef005a082c7ef8951136e10246eb83b5133e0ec44ab87190a26269c4be80210c6a18f44a18b491276164c66289af0f921c9c6d286f109920ddc12c8d670149164e4be80210b263cac2b18d229cdb36c4017898b132e00340078011136e00b410584091bae0ed44cf83b112ae1c644be8975004230b424b8f5b0d661ac470680d9107e14f459f4db1805e262c4cb800d001e00444db802d041610246eb83b112ae25f44ba80210eea20f44b98e6d1d9225ba4cbc00d001e00444db8dd7115e00b4105802f13160ed44cf83b112ae1c644be802118aa25cc6d88e711e5e21043bf87890d963b245a489971ed324ec7b2c04720223832764c513134e082c016802f13160ec4039876b0efe26bc3e487271eca3da2738c011001e00344db802d041600bc4c583b112ae31544b98513134e0c5419189af0f9221043b58e711ed225ba738c011001e00344db802d041600bc4c583b5133e0ec44ab8719064636c413486cb1c1a13b42af87891bae25f401088430c7e3b242c84db18a26269c008800f001a26dc016820b005e262c45783b5133e0ec44ab871918aa25cc420876b0efe26bc3e48db1062a39c43688f9d1ed3144c4d3872720be205a738c8af0a26269c008800f001a00b4105802f13160ed44cf83b112ae1c6462a897310821dfc4d787c91b620c543b586c1134639c4137804712de1c9c2d088169ce308c413286f90de2129439384ed132d36c638c8011001e00346d8826d12de08c46034dd78022003c0068dd7136e39563c58e23880e21026ebc02f2009355e0e4812499c7197c63c49878e522fa2017c0e3115e26cc01748078e36338a017c0e3115e00bc10c86a592fa00841ac835d103a100c2e3849920c100be28989a7005a22bc1058011001e00344c383b9133e261c071803100560044007800d0d4a0d647098213005e126424b849112de355c39789c509964082017c20b04a200c40158011001e003401785c7209620642d486cd185a271437d871112de132c1488509135e201c37b4513805a22bc1058011001e0034289825f076e0ec44b5896d01c626cc3528359001a0044007820b005a144c1d8896d0772267c1db896b115e097c07189b30d4a384c7ed86ff0d5a25f44ba80210426388c6eb904b0d99375e4be8021093222944a28f7b0c811a96071897d004220742e38499092e124435288a9116201340ed813c9aaf25f44ba802111622d2444a88ab01f23e9a4d9c40104360d724c9c4d70bd51d0e07a83888a27268c008800f001a1d0c4a18513133616c4008800f001a255c38186ad005a22bc1058dd712d6264c10c820d13160ed44cf8b911c6e26cc6c486df1aae3ff47b94e47868a0f4a6abc70312fa25d401080d91e7e0c5c17d8271026611b24d9c20d042e25f44ba80210472098c58e88bd1ed2038472386331691264e008800d001e375c4b58957005a22bc1058d5713660ed44c94e4981f217626abc011001e00344ab8e670922126438186ad170a375c4b58513133616c4457897d12ea00845c88e371c921b7c8178d571c4a31c458e863716913926289899b1c6e16c4008800f001a255c38186ad172225f44ba8021047237bc45e80d901f224e47fe8fd30bb2163c4db89bb0db63cc48204e3781fa38da6abc0d901c209bc136812d1aae38de3308c829baf0044007800d12ae1c0c356802d115e375c10547438022003c00689570e061ab401688af04161d0c6ebc3bb0766267c4b68f6f04323f0c7338b851c6d1d0e289899b0b521824008800f001a255c38186ad005a22bc105896b1bae0ed44cf8b910e863f9c36f8e4901fa03e47388fa1041a09bc136812d0646355c63889af0c7e3fd2724c8af0022003c00689570e0600b41058dd7076a267c304896b1fce40bc289899b0d5a1b7c3d087430b522e44641900f1caa076c7248e718f821ebc73889baa05f0c7410b826c9cab144c4cd8011001e00344ab8703115e25f44ba8021026e04ec07080d91aae11b413682fb041a3cfa6abc97d12ea008418e831704d239546ab500f8cb6082c008800f001a076433481bd137611a44398fdf20853f9e3a18513133616a4008800f001a255c38186ad172222bc11c82351f42320c7f381d9037a3fa609d826508d93f9e11c82351f4216a4381897d12ea008458e8f3f122e036463885c71ed204dc24c826303b619047518b829f4325f44ba8021205d1d0e289899b0b520044007800d12ae1c0c3568b9112fa25d401085d91b121b7407e80f9047237bc58e849108fa245436685390e86146a7b4c5a90b8e124438186ad12fa25d40108139027a03f407c81db1bde09bc1388217062e39226ebc011001a003c4b58957115e264e7f3896c8a270044007800d0416144c4d1901712d6255c381899317ae3fa42f68fa093270044007800d005a082c45785131ed226ec4d18671202e403c1da899f132620944db84e1135e) (ReplayFast.packedGroup 6 0x26f405b80b1014e025c318883f0ed61dd451485a90b8a170c4ba8487092e1e8450a90050a0d0dfe50688290dfe3f9c72b885d11163fd450486ad137a02dc05980a712f61aac32d886510c2109421b84350f421ed445b8a2911ae403c50a84af1a3e1b847308ebd01ea08c41bf8a04a01f1b5c2e680b70162025c8078f3b8a1a3cec287500f8dae173405b80b1012e01bc40490050a0e2c6c250500589ba120c3b04fe78d5a02dc05980b1109a22143558a2d0cb61eac5f589c910d212942578c7f08662854243850d0da207bc7f34ff58d5a173405b80b301623fd451a884d110a1aac516865b0f56272443484a5095e31fc2198a15090e143436882131fcd3fd61a4885d016e02cc049806d00d6025c41d8405165e307c62a84230ed618c451486ab0cb61a5443088650f42329431187609fcf1b5c4de80b70166029c42688850d5628b439d865b0f562fac4e4825f10d2262c25b84351fbf024447c82409f970fdc5444fc38eda1d3a7dbc38520060e0a7d6c2b30ecd104e208841300f93e9e4638968969b1d641708b4d0f353e8622587e310e53d4e1768ed29d7b3af42ea85db0f7e20642d985b51ea53e761a88f7d8d86207a7bdc4890b820d741ab82cf03e60cec59f4df78eda306a37bc557034a01f22dbc5b71bed070e2d08727141a132c2f68d6f1efa3dec250841f0aaa1bdc7c18f0d0cfa1aac0e185e89f071f4c33c85848def1f5437b8301102d3df65068727099617b42d08d6f18223dee00e86ef0bc61bd43ea8db89ee7184c77c88650ad206d405e818105f622dc4608b1d11be2274720815f1ed70d0c40f4dcb8c36184c0da81831b953cbe3948f21849e1bc224ac78909293c3650680150026005c4e04f0390c62f3c81382ef163939e64218e7910820f4c1ea8bcf08d2119c2a28b4905d206ac58e4ee1955e342c54d4edb8052009c36a4ea58de23a943774ec9898a010a752c4c504ae010a738d01b067e2272736c6c31e4d25ae5008015002e004c4b54e49866a3732716c335071a0db2708cac91d062a826ebc321169536ee2398ea4801b00347904db9801a3b6a6d9c00d1e0536c60068e2c9b5300347084da7801a36a26d1c00d1b75026e006809a97e700345f94d67801a369a04cc00d013100fe006803e813b003404e4041801a01026b0c00d1b45010e006804293e300344f8464d801a19323cdc00d0f3532ae0068d6096a700345a9407d801a01f25a7c00d169d1e56006879496a300345a84c778b52317e19a881e967b06940cc83e8965b197c43049bb8d5e207a4d7c5490a5d26ae0cb8178934f0b5415a4997801a265a4d1c3931955266e2b08f0c932f1e843d589f112c9262e334843710d1260e202884892fb12642488b3c92eb210c43088631eea0d3c0de881b017e0f2c36e86df0ad607e417b8369012222ea457cb91096a1a9628d847c84171ab4018802f014a082a2c9c5a10e4e1422289c5d90ad6175a017cb8313a200ba105cdef163a09b41658b48814b08e471286de80e303f42eb81b1026d00c610b802f841a2cfa016c5a90b8e0864008849106b20d7440d833b1f2a1b3c44e82d1116900ae4d988b080430034020803f066a0cdc4e08cf512a10046109833906b1003e0718806801b082c008800f001a22bc016802b13060eec1d983b7133e25b44ab82190e3200844d586af1ede1de436886a50b7e0394831881e80430034008800f041600b40158983076625b41db895704320eec4cf889f12a2144c4d3802106ee40c43ee86f90de213242bc85930e7d00860068011001e082c016802b13060ecc4b683b712ae08641dd899f115e227c4a88513134e00c401780210ed635cc03a8071014901d63ef8f8280e3082c015898300220034007802d0776267c1db8957076625b410c889f12a204540ba81d503c2268a010c719043225f44ba80210d9e1b5440d86b30d62379c1aa8359080612645a2402f801a0044007820b005a00ac4c183b312da0edc4ab82190776267c4578719113e254428989a700e201d401783e702f6028408a852f071208c41368323135e1f242c9c7610ed61e3c6dc402f801a00440078943041600b401589830776267c01789bb115e0edc4ab8719076625b410c83ef06ba0d5440d8f6f0da2164c32f89c518ee039403990628b270044007800d041600b401589830776267c1d9896d005e26ec1db8957115e08641aa881b1ede1dac40e835d017e250c44f897d12ea01d44328861086e10d43d087610a2214bc309861b0ab606346e54031801a0044007820b005a00ac4c183b312da0edc4ab82190776267c457889f12a200bc4dd807100ea196c0188db307ce21841f787a106aa206c7b7876b0ec215ec29740318cb60044007800d041600b401589830776267c01783b312da0edc4ab8219115e1c6444f89510a26269c01883ef06ba0d5440d8f6f0da23dac0729063071201ce118902e806308641058011001e00341f283e70562073431180a50fba19cc596876104621dac1368b2f064626dc3c789ae805f0034008800f041600b40158983076625b41db895704320eec4cf889f12a2144c4d3807300e2112401789af0fa221cc43b89b7084610147928be71b66073481d820b08923eb2017c00d0022003c105802d0056260c1d9896d076e255c10c83bb133e22bc38c889f12a2112428989a70646))) (q (q (ReplayFast.packedGroup 6 0x1e243c58c95189a31cc49a8a1d19b318d47544935879e28d450c80b306c602dc35585ed142a125c3c4878b189a1dd4514877f137a029c4bd86290c4a055c2968e0d19b2171c31f883d103a16b42d788b5113a07b40f8893507b2403a706c3cf146a029c4bd80e100d222e449f88f120b2383410e81ed03e624d440f81770b7a40c2626c8190d621acc62685c69f3f125c38b8c2d1eb6210441f86d50d621acc31e82cd18993b561e78a3510fe28b43bf9009185a210441f86b10d66101c31e8c4c99df01a44a94c95937a029c4bd840517f2307c59784930c7e3dea5e3c76b079e210451a4653880e119a20ac5610ade1fea1e7c885145a220c5188879147202cc1e780b7178e196c3558c95143217c450085ed142a0eb44de80a712f6125c425865307de2fe45048415142210b476a8bcf08d2119c0d881db06423b0a64ac0b3079e02dc4418a3110f222145e3865b0d56024c04a80971472197c50e8a2d0cce19a44de80a712f616a44258653192a0fbc66b8a11082a39bc1d19061025217ec6778a15086a10cc24b8f19163a23042e388d501ba04247cf5061910628c404b80950126221443c8bc71472197c50e884b0ca602cc1e780b70cb61aac5168c9519ae284420a8e6f07460fbc2e689bd014e25ec50086051e0a038c5fc84df06ba41844be50699ef23262830d06101bd419e2968624a0c316a44de80a712f628542fd8a0101f2038c61885c706ba0044248897d043222640c488ab009a04f273ec32308dd30a637c86ef05021cfa329c0950126025c6148a1d0ca6196c4428bc68ca70f3c51c80b701661aac4428bc70cbe28642f885ed140228542d584970ca6171a614c3cf1472323434c8885178e225c5168c950c5218942968cd7142205dc49a82b31851325605983cf016e196c35588970e8226f405380950126025c3d0856f10be1ecc64a87630a5a20943148e6f1cfa28440bb9060a0c714443124cef937a029c23384691f320c6c3a44bc7978e28e2646c0b70166323435543cf8c8a0f3a646c671025a28625e3d005145a32344de80a706ce33bc50c8865086a10dc83181290bf628545e385a91906125c46085c711aa397c0845063943220a43028a01085a10dc21a842506ce20a44de80a712f6137c2d48c830baa03d407c84a510c21e843d587b1144a2c7446380910df20944720892d07060f1c40f84bb0692002445d4cef991a1a642f885ed140228544328c791452213404a8093012e109421a842d086e28446778a1d0c4a18a4427852d02ee0f94830c2b3126933be24b89bd014e25ec2d588610b8e170c3d880e101b218cc58e8e4116921e0c6164c8d909a1c4405b80b3012a024c04b86ab025a28643388c8d174221944308a0d084a1eac5128cef071208c41288a05064609b441282191cdd33be049806b023e05ec4278ca4991b0e6464683ad19dd417e4328861116210d421b8fc497f30e9c60e80e317f1416e3fb846aa0970b2c2335043831e0d5a820c38905020e0a81dc17707d540de3ba86cea0632ef45085021812a024c04b8635144219d450e50118efe1b32807c1771421398631a883e9bef220c43e8a3509c228e267ec7131bed32760bb862c91ef1e843ed87fd0ede28a21e0c8f7193a20a42e68367094e20941e04c9d946a288441485cd06ce129c47b83c1140a0e2c0968a39016e02cc43f8a2d064636f45088cfd0d560d7c64e4d4b81aa171264ec0b30162024c035886f0cea0f9c0bd80eb01a2053247bc5cd06ce129c1c5812d147202540498097077a39bc64e840511ee28d267fcbdd0de1327619a80b5016602c44d18357041203541488d4b0299322e2028356894f02cc05880931fe90dfe2529034863302d40588251076e0a5217ec33f04663e02097c43f0f660c6411b82fc825b0dfc51284a70df633fc7308c8b142a327407a80b3016216a424b8fe10b86171c06a818d029a280409780ff01fa04b450684f10a7a26f4053897b10ca218421282fb07122c741188251169240bc5024c3391420d1a253cc8b142a0dfc5128c9d01ea30cc67f87171cc2129a802cba11419129e07a89bd016602c4053897b0b52125c2ea85c30b8e129425380d5031a397c0a68a0101fe04b450684f10a7a1bd41188251140a00c41374c33816602c46194ff582aa054c06681269fcf1dac40b4ebd8f421bba64ec37f19fe39846414c8b86fe28944de80b7016225ec26f8cff1cc23af437d872f0e4e28145168c8b0bb6175c43084a5103216d42d987b10a0e12ec24389270da2083444c4c8b86fe289475e872f140a02cc05880f5193a0e2c1d78c8a993b03d45128727145a1cbc50286fb19fe398405b80b301623274500814d1fea283408381051fce121c28384a51d413f9e06a8fe70b8d3fd605880b3029a03540a9872f140a1bec05b80950126025c7fa83b30a0e39bc243821912e9327607a8a2519fe398405b80b101fe03f407c8a0d1fea32742834ff58dd631d41c44c9d8e4e28b43978a050df6121c43089bd014e25ec3d987b1163a390436686d10efe086464e8a349fcf26f4053897b103216cc43086d10f661ec41068b1e9d7b02dc058806f0a1a143c23f84a09cc302dc059865b0d562882619c38b02a630cc500437f86fe28824bac6d110360d621bfc6ff105202dc0598fe7146a25d43558c0506fd25d637f86d70b9a) (ReplayFast.packedGroup 6 0x144c25284a7037a06c447b8323140a28041188251141a28461cc837291ef23dc235846d142221ca253c85d079e28d4514866d11ee25244398425161912261e78a35016a2c5443e8a3110fe28b414090210c7a18fc2d48129014e25ec24487a1037e21cc21284a71452396445288e703ba11ac2368a1187ee0e64508844914192c361e78a35014e25ec47088b103ba101c2354a29937a029c4bd86058636375a253c425020e06b4506844914220fdc82d8840891301bc51283cf146a02d458a887d146221fc51680b3050218c405b90210d5617ec50a871d0c6a18f431f85a910ba04a4053897b196e22c445a88a5129222b447384890baa129425584a7020e06e40d68a0d0c0a0c8c50282511403335437c46058ffa20f423544a7879e28d44de80a703ba22f418d88f70ffa21cc41e842508d5122638e81bb0ba619b42c584ef1e620122037c3cf146a02d458a887d146221fc51680b3050218c405b90210d5617ec50a871d0c6a16a442e89bd12f612bc61285d90376129c36e806f0d721adc2e384e901761584005860480df12bc38e85a90bb203d431e863f137a029c4bd848900de28340828d35112a396445844a7937a029c0df87af124101be38e8093012a025c31a8a1d204218f431f8631137a029c4bd806f140a0c8c1d584a710e60e0c3d083b30ffa39bc41e8f7a894f1094658406f816602c41db814b1c1a01b40378b0d0c510a0605a8b150b5221f4518887f145a0f3c51a8c7b090e31341408a0114490a061408a0d094e281461d8318894f0a0450685a9016602c438f83230b8a03540a6815511ee03d41bd83c197be1762140c5a90b9a02cc058809501260d9c1e084a70b8a0354664814d145203d409387db0bb2006425286f90502096a626c0b5162a31ec2fd849714292c5650c85f1016e02cc50c83630cf61aaa500c0b3016231fc63885d901aa03d40a64935884a33720b1c20507d902d605a8a310126025404b83cf146a058c7378b2f079e28d4443877f1459058e05a8823146102d650083ad079e28d40b1863d0c6a18fc49a85a9140226f4053897b016a283407f8c810bb2144c58a840700d222c445a89531e5a206c73884b5189a022c217866d172a0dca626c0a7137a25ec4588f2d067e22e447c8b491e2e2c741b981d91fd2090a58ac0ff0a2632041e78a351082029c4bd8b15059601a45a48953189a19b40ec843108d131364de80a708663c0c2344b15937a029c233842f086610c4490c8c70c0b254c33640b5926a0f3c51a8a011052024c04a809702c618d450e863d0c7e18c42d485cd016e02cc053897b016a206c58a808d011e144c5e580f5147221fc33a8a2d0d56396430288b9169224844558e79192a2104233846f0ede1094751812b14520e0c2e383c7090e313264ac51301ea06fc202883d14121ffc64a85610ba93a8e1b3842508860e0c19b83b1141139e626f8323140a0134695845d08ca04f423480e307ee282450883b11c1b11241c14b15926a0f3c51a8a011052024c04a809702c618d450e863d0c7e18c42d485cd016e02cc053897b1c1a21fc33a8a2d0d56181426f8e59169222ac58a80fd03b2175c09d81bd1846013272cc4071d712c560498095012e287433a885d079e28d44de80a71276252c58e858f0cda0c6c2ea84a51cb23cc44008a050df61c1458a8a249cb31e8417d88731963119c2248cb09c1b24d41e78a35140220a40498095012e058c31a8a1d0c6216a42e689bd014e28e4445812d19721a643028e0d178e37dc58e8863144a0bbc3d0872708ce3a941fb8b61142138361e78a3502c618f431f80a712f639545a44ce181c60d7265cc0fd0cd2175a65bc78710820b243fe40b5926a0f3c51a8a010b523f6c50480b50a2603d45e58a3910fe28b40df8c950baa15847988a05174608c41288a250e0a1b8a64ac4b70abe28947988be3140906fe2b78e58816b24d41e78a350b52207c4148093012a025c0b18635143a18f431f86310b9a029c4bd81bf1472222c09686990c0a32e464a8a11016a101c5a48bc710c621943d086691bee28945b08ea4978f26f40538435086e2c7205ac829126a1734096860519720f3c51a81630c7a18fc4de80b7016a029c4bd8841178e205c3d08863131610d47518b1c992b26f4053897b07ee10b473c41bf879e28d443f8a2d037e284444bc3f71a5506fe49a80b302c618c405b8093012a025c1e78a350c6a287433a86ab140216a440f81bf112e19d443987db196d31365188a2d016e02c443987a10fb6289438286df0dba08c425284af070228541d8873b0a1106fe212844916b628320b1cc4d126a16a450085cd079e28d4053897b192a28b4443887f146228e409686050b8a036407085c3108620fc5de854305a222945a488df02c606fc6fb8ce1144937de4de80a71cae2c74672c43519371f0443141bf81fa19a48138437037d32561e78ce4989b0f3c51a8c4d147221fc65a8a2c989b24d432f85a9137a029c4bd8c4c926b0f3c51a80b701660254049809714320d8c49a8a310bde1aac3388a1d0c6a16ac4438a2d1bee289464d8b59142924d650083ad14320f3c51a89bd014e0254049897b012e24d432d867b0ce228e450e86350b5631362e285c310c212447b9493586c628641e78a35016e02cc04a8093012e1aac2f68a150e2e125c76a8a391f3e)) (q (ReplayFast.packedGroup 6 0x3fa63b18a7e9f87208c7e1887d150d3f0e4118821150a3f0c7f48a7ca00b1ed405b4fc3910e208c4108a851f862a043bf900514fe403c7308a78a01f208c33986771cde20845428a810efe21041f7900f0ed2188c1f590319f1a29ca810c255040d403e183900990561bc2802c65b18f13f0e32d88230f423f0c8028861150d40162c186810fce39ba7e1c583104620845429005150e1a0433a8fc31cde29e454087e30c6a332453f5005904629f44108a851fd313847edc88715013f0e2c186810fb239ba6c8c6af1b213e9e2578f9d8e022fc27b9ca73067a29c27aac54b0a613c2610c8a5a9dab073c2294e718c5e18940cc81789c73208441185e30bca20ac7aa8ec71daa39c42bc80b30906143c7ce8873039e2f8471c8f2f06120c0c7848113009e3584103822f00f60b847b985309e1301ac2f184830af21794417882b1042208c784805118ca00641478629045a152c7d0c0770cb13e7641085e30bca3d5473884830af23c3c411886d1f3a027c0e487ed0c521d7c31883ed107e3e843bf8a809f4332f47cfc77f15553e7679787e3061614c403c807b0a96108c31483e51ef703440bc4f559e1e3c444118f549ee721cc3b181cf06123cba7aac83f0efe307c5404f3f8e021bf455e4f2f80d6004c6d94f1d86121da2627c6ad189d3c4631a8ad49e1301ac6d98d61024638e47424e7180d617944158f0f1042208c7638ed50c5e18940e480d1033218c46bf865902f2155c7388f110a1e131c2618f091b653c4678788231e222bc46878abc9ce301ac6c08e711f5a3e842c080171ac13c463bf8f11130629f2788c77f19d6260c53a4f0f904221f45754f09807a112c779c2ad07c93b562d3862f0c4a06642a886588b4f15c42a385a69d8f107c31786250332154c32c4eb9849a0e02752c06b05621e6a751c1a1084539e626385e29ceb01ac00a8017002626da285c50b0a1a153c2504e718ed61d846c04e3b839e2dc271cc06b08a2113c5f08015002e004c6b08db310660e12706c04f052937de1878bde9be704842f24bdf80d62f7a6f7c06b0d1e36fc00a80131e1a010401f83888ba31c0c2e84d938efe32a2679c25f1de530761d38c1c99a31d046c947eb872233ca3f4c77919a119563f480a30fd5194632880790ca9379e40d8e7099d31c4c6744031804e00c24bec02712f9375e01d8f3e9b530d2471c4d57807237ba6a8c3ad1fb5352e4d28df299fb1abc7e14cd587423f6a669c39f1bcd32c638a8ec693a31c0c4e84c678d6a319a652c7031ce932563578cfc991b1f54797499b815e266a640c03b1e1d0b163ed86f883fb0b140fe4c7f860e38ea059c5790165269e10189a698cb03447884c4d80d60054009801712c930266048c34987703446ab4c3580d6004c00b801513e1301e54d882115312f860358be097bf00546d440d781ae0d62383c7071ea92f1e2248380971704641d98384962b0fdc4f04b0d886638b251cc2cd059209b251ac2030451247648e840e94632e2c2834a2d85661d8a514c0f51739289612483809443109c6324a198c460f9a50ac46908de0bb41924a0d9aa2170a504c0fb0275281635981ef0d9d28067d387c6937b1db43fd497b8e22334a47bc7d1180d129e3e0886305ee0a021fec3fd1e39124e104876b0d9d12260928fb6879f0b2c168846e86c70b241924319886e2192140c6ad0dbd04b63c188b0816f1ab43818c96816b1e9469140b38906135a035c06b144102c60c48468814f197c612409790ca01b60dc85d680d70f3c51a80b500d617c42fd8a19142a16a4049809500d9024e204806f8c7e210a036c0b500d617c450c85a900de28e41e78a35091228c45e58281025226f4053897b00da39544528b49117a239c5e38df703ba218c51287b305de28b423683ab073228145068729063101b603680b500d617ec50a85f1143201bc51c848914620a041e78a350252029c4bd88a911c224e445881dd080e024c1d58399140a01245068097144a349418c84250e5228b41908b0c812f1c2c257884109de1e1c82c4093880e2104165846e80db02d403585f1143216a42fd8a1500de28e42448a3105020f3c51a8129137a029c4bd838b179601b421988631f32024c50483bd140a1c8c04a8097163a22f45a4831d1619025e053897b062e38942368467059a22ca04ac63d0926170a049c9bd014e25ec60f83350c7a35646228b4a80db0f3c51a80b500de28e41408489146201ac2f88a190bf628542d4838b179604a44de80a7012a024c4bd8097141a0edc1d98a051cde1c8c2028c1f165e18fc31e8f7b0b8e03747ce8355067201b443184691c4a1d22036c9bd014e25ec21a8bc71182226446a81091e1101ae0378a39091228c41e78a35016a02dc05980b1012a024c036806b012e04b450c8363191a1aac50e865b0c6a16ac2538ba110ca283408c83b3029a108c6a18ca4894f02cc0588d4b02a912260378a39016a02dc0598c350bfa1aac32d882309110a060378a39086e129c518828110c9129e05980b50bfa01bc51c8c35016e2ecc355448989120eec8024489816602c4035815502a60334078428180de28e405a80950126025c334866514320d8c50e85f1191901be05a8129079e28d405b80b310fe21f45168a31162a16a414086310c7e18d431e90210d5617ec50a871d00de28942448c830bb2) (ReplayFast.packedGroup 6 0x36fa327c06b0c9d1936035864c8f3701ac3cd4cab80d632aa609c06b18252d4e0358b5296fb01ac5be405180d60142029c06b00a52dc60358b7080fb01ac03e4b4f80d62d3a3cac06b0f292d460358b50964316b42d78b20a1c701ac1f283e7055605bc03e50e186aa0d64368818b0a8622d286fc6ff04362e0c1688354a1bb1c9c3e990db89921bca86cc06b17be004c00b801500861bca86bc6ad0dfe1b3281bc6af206d435616f822ca1a70edc6f450d187423c12731c06b002e398a669c89916920ce466950cf8eea343a866c4331609432e219836e9d230e64748441380d6104a210c1a508414326035872b0a1214142ff8050a18f109c74850c580d61e543b150c38bc617ac2fa81229ccb01ac00b8e649c7701ac1c286f51c761bc2860c67b112542fe2be90bd8c5e2e7431290bb8332216a85cc44b07ca0c2c4394d6383a6358a85bc30f04b542d66f388b4a1671d9c3b0830b056942c603580150026005c4a850af884e42ae1cc8ccea14b0c2415a509d8af2120c297508b8c8e18a2835c01d0a520ada819c06b0a4a01f47c1c6471ef705a43144ec38e5a1bc25c7c72f171d371608f83889a93027c05184d50036049249ac7e710e5216e0e48f7a90af36b45418a071312272c2129091150e24d42ad88570af615f42bc885b14ee17ac2f18d4914fe14ac53c85ab10c621943328a7b0bda17c453a8a3d092e170c31b8dc50df229f435687c1185a31cc1678ec29b8b03d4212823106fa29c41ce83729a9324d442b857b0af2216c53b85eb01ea15f46d68a8321222a1c2128f7110c629f43d286f90dde2a04118837d0e5229c46e2837290b724d442b908b21222a1c2128bc514f214ac53f88630f4a427453d4857a11624d47c18a7910ae15fc312864514f5215e42b9091150e216c54090a50f421e943b08a7e90b7215c49a9091150e109442d8a7d1ee240cc53f485b90b629dc2d48f8314f224d48488a87084a1f4c6d28a75092e21942e1865b1a91216e0358f8314f2215c8458935014236b45419091150e10943418625181a18bc42d8b5307c61d9c53f8f7110c61e943578a7d0f422a046d286ef0b0a29d44098c7304120b927c1c857126a42445438425178a218c53b87a10ec229ec53f8f710f4a29f45408dc989a616647c14857926a156c6d68a8321222a1c2128a071312272c3b5906b214a1e8442b8a79178a219453b865b0cca178c2c28a7b0bda17c42cc8a75147a2a047ad8c2d01b21ecc6e44857a116215c8488a87084a2ecc31250a5a1221d2c543506ba116215c3b5893521222a1c2128dad150615fc3128a79178a29dc26984c714fa29d47f4c6ad185924d66d6882700d641ac7f48a7914f624d453a8dad1506191484d87171c3630b47378be104121abc35683110612081c53f8a7d215e1d8c3b486f90f2a120c0b6896ca0d73fa453c8a7b126a29d43b5908b0c8a426c737831106121d8c53f8c9521393fa653d8dad126a29d48488a87084a2f14431886514ee196c7f48e6f039e17ac252906b104e36b454184e90fea4272835cdad15064244543842510ca196c5e28a771fd239bc0e785eb094a29ec83585f1147a19944318bcf0b5624d453a8a071396429449d8b1d0f66125c27485c30a7a4162274c717092e13a2852cdad150624d453a898913963d6c61680d91c813fa68488a871b5a2a0c21288650cca218c3d08bcf0b562f1449a8a75140e26244e582e706122c7446088ad12521c5c24b85c30b8e18dc7618fe91c3630b410b86b10d5a390425f80d9009213b27f4c76b0ef23fa249ad0a514ee24d453d9091150e10945e28a791b5a42c485781cb1cde0c24413884b21222a1c21290ab1fd142be8578628a16336b48488a87084a2f1453c8645104d42be8488a87215b10945d94935a12224d454350ab90c61e9484e50a982de0faa852d0a50bda29ea852d0a91cde074c85250a9a1222a1c2128311061a0c247218a7d1ee229fc3b19091150e10947b88a7f1b5a209c3c78a810f56272443484a50cb6178a853c303102d41ae737906b214b073c2f250a38f6a29fa850c7351c19427e1d68a3ca13b2214540509b83a642660e58628a12f2a0c1cc8a70a12b0fdc8004ddb9bb6039a849c33d17014246845887914f5423e203832108cd212620480b1109142362c68ece9d230fdc19e8bbd1f1a3aec6e183d507a615140c1876f1162263c0fb8e909f77186430981b71f75422e6d68826a1130a6417250878b5241ee19e881ea0d719e433e8e6ea063047404c4fdb839e034a7e1c3bf1ad136b64118dad20f62a0271cc87d105a38e21bac439067a0dd26d6c82310422a143bf8dad107d043e08780989b5b208c4108a851f861dfc7ed8a7f0c6218d48358a790c5236b48184867884a219a842c1d103a60e0a841c2d3065d4206063815ea0ff0a643a8507d8be602ca83dc88714f541e61258292a0ef04740b980d29fb7208c7ed8a7aa0eb17bc2f1506d84b21bc27edc82320da3f6a839cc9514e941b68368fc390463f0c53d507183a61bc4377906f8afe2f82836c82320da2a1c43e8a7aa0db208c4108a850f4a2dd42888cf120d7208c4108a850c6218d43128a78a0c320ac3774dad80d605dc0b781750a5614942968e6f00fa25b4157900f0ec60c446d682df07c9416e0fd829ea01f01ac296852502de05dc03e8b4d0135))))) (q (q (q (ReplayFast.packedGroup 6 0x21bc8e888910ce647fa8f4c41f23d21894437865b110a10948fe400f873e003a902caff0d5e4662901cd6117e54806009801ea3d321a48e491e9083e109424386fb23c618928ffc0170026398c8f6c9731892007a8f4c41f23a2121c37d8b35002e004c73a8d8b9b1625ca8e4d1c9083e1094243844b0c4a196c8f6882123d2196c44291fd90ca2bb28fdc3a3071a2a628f6c48723a7196c8f651c9883e47448e48459083e474459a91d313eb005c00989f5094147de57e86af1d8933a657f8ac316162c143578ce8a3934724410809f083e21a431691c90c4a21bc22a91f10a02196c05191ef084a121c8fb91e8a3f3065c42d51f7819e1bec3938735110a341434985e706f2216c03b819704520d9442b8e891e121b428e4c41f23ee1892067c0cf239147de24386fb084a21bc8f151f59b0221028f9cac316162bdc6ce8d0ea3e3127c251801b13e9153e27f854f094547be279847f093d47b637d91e0a3d72a1c5378af71b3a32a28f4c86523b9479e5608afd15ea2b442758b02a3bf36048ef51e5861a47661568206a39f112c226801490d3473c4348425090e107c7d6862503a600545f0844b23b1478e32d91e190ca46c28efcafd0eda2c0a8eecb0923b72bfc6248b04a3b30ab432d86fb040e082443291a115fd475e5568c1d1481475618883090ec5473e00e84a1083e01e48e751c594de2c2c57b8aff238a2c128e9c86f0c4d473e8e791d183a6072c31351cf803205e431651cd88a2113c00a51cb8142028c22c51c9832a05e28e3ce89155d467e8cf8b0297870cdc5e151c586461e8c89451c382a2054c0cd80f0a3831ad436f51bf8b522b328deca81177e293a8ddc5a9154146e628084f30bc521a643480a30142007400c84a1083e01e40bc84590c571a2431551b79a0a46ca8dac4af18cd46ce3688cd114fe086453351938412464a8d8cd951615464e68286d09cbb397457d4869a32600744348731093d21a68c9801d090e1bec20f849f0e4e1cd443451af904a22328ccd199150d21a67d686250cb619cc3448868a35b082436848699a0a1094446882510ae46648d588690f6a329c53351ab994e29928cccca714dd465657a8a6d16de2a126c9ca6f15ee364c5435193a332464c00e86fb0942107c24f807b0e561cdc8ca4ec596063b1457e51959f5a18b41f19195104608ba8cac207046220846d6919523532c2c57e8c6315e9469e57c8a6916022a043578f6ea333464c8d1801d233146964bd8afca34719cc44851a18d5e1b428cfcc4915f946765728c4915d1466e5678acd18922b2a8ccc6250a3a12828cbc33516ad46566c08b2ea31f463c54151938d12464620f8624a31f2a046248a7ea31b106403e518b82de06841f5518980fa14946b351878ec61e446559185882642a28c1c30d08b546060e480d1024d45fe57a863515ad45f637f8280a2f71e8c35a87050db91ee611c87b90dbd450600a9140a2f31dfc36751778f9a1f3c797517598f6170c2d58ac4a0f3088483c5173868a207a8b8c7db10e545be3ed8be4a2db08941b2516b8bc6179426981171e5d37660ac8dd89bd70eac6f5511b8996446a8b4c30d04b5459e228868110e545963b78c7ca2c707341f68d6305ae0ada6dfcdbf0d1a21bc4358def225b09641c491490bc236aa6dfcdbf003244f4896844f08a244ba896d13d10e61bb46e24dbf9b7e21cc8a68457229e17aa6dfc44f08a221b4896912f186a02746df916186fa1be28afc175189945764878a14a2b709341c45159889e114400b5157849a0e1a8a8c3b722a1452e89e868f229536fe00b84cd1b7d4556228811b0711436e3f290daa2a709445c7515188a204541c34ff18fa23fc28a7c4d1008545360909114a29744f43468012a29340fc1c48dc5222a450c01f503f88a240fa327c4d30c9e11142238c34a28f37dc37a51458df21f4c3ea8014a287134437c51418026005c4bf513f8b06074c18880149c9f076c727513d823e17aa89dc7df0fba3cba89cc7d30faa3cba89bc8ef116944d634781210dda17aa899c52d216541fe83f83e4a2630ec4692512f89a2134c0098042a25b095c00a87e51af144ae00b8013002a2712894c76f0ff911c623885189c532ef41ea86311c51449e14a829305b60cc2892c3b11d71448e5608c55157544861d780470271447e1d7804704dd447637882591811446e39786f2a23315cc26a511784b2113c1c051158fca1f9c7974dbf9b7e17aa889c4c70bd144461b2814b033a079a819c6772065443e3e7910d8656205a7e2c7bd1f893b3e7cd8ecea21718d430c51099022202417251078c5218940b78e7f8a4a01f2107c405041e11a45978c1f05963c0c0c48e7e9abf105c6af5105875a0e6451f5103875a2932880c44f126943fe56687ab159143f61fb842d177a3e3423484670c7218ec8258b491e0543ee3d88efa9d23109c74850f9855e005287bc6b51ba943d621683d2a1e7106420b807ca1e310cc54650ef84ae116a876c3ab14bd30664318bcf1831412e168904a85fb0e5417e50eb87c64292874c7cd0f9e004a873c7610ece0c2c3e68e64a1cb1bfc38c8a64969b1c64536406b80d62d3237bc06b0ded0036035800c9b7301ac6dc4db380d636ca6d8c06b1b61369e0358da69b4701ac6d14d6780d6359a00ac06b0029004e0358012802f01ac00b4dbf80d6) (q (ReplayFast.packedGroup 6 0x4afe1ec83d505e60a7a95ec68b0912407a95ac01302da4ad295dcb93131138465508a8d084e384295cc25307110ad603b816d01360ad295bcaf313b22a62951c6d10d9a1e0c89bd137043946f62138a96a323171c0c685c2a1670cf454c44ff986a36ac4f842bb98220aec20f8e8a857713fc15d40cd819a00fa27fcc11083e42cc31242bb98220aec24484872322196c27f86750ce619c4681862d237a366e39d929f1b3546f632d8487094227d403c885b2512366e8ee8d9b23d146767a48a5089ff13fc15d889089ff13fc608919105761a243428d030c5a485424384a1093e01e4280850310b6079c0a68825233646748de529b8ec20c2c3b344ff85764a6c951888b182219d459b92770c4a18a428084ff0a4a1aac0e0819324da4ad6954807ca00f004c73a8c4d002a401c8a052b3854a4ac404d50b39822128420f807900f642ca958c247040d4abe0098e75189a005400f877f21ad4ab610f8206a557027c3f8927aa5531f8c953c2a50ec54a960b98098a5470aec44952a1a2e235cc345886b058a1d8c1838c34a537304494d529fa50e481e126838107120edc903529d8fce093c37c529b85761bec94c888aa52721cc9498624a533477c243841f0c4a19d46c18ae4a52f19c42f1529589c22a5a949c57d1a054a4639a849ea51f10cc544528da1f21d8a859c62d1b2e0064859528b9d16149493d928b0c5149ee0b4817324f601f2945c6771119485631292150c594a0e757873d0f921d8293dce1701310aee15d841f16d549c65688af5184a2b02928c42715353dce6848f72a41f0e0c1c0803f04a63cba15dc2bb110a0aec24f8735090e1bec4128e89241d48560e680ce8577494437d927b05761c9c24391b10cb64a0a8feccd1093b47f443042bba4a249ec9388c110912121c24e807900f60aec32d86fb236236468f08d9124fd0aee33886731a0619dc32d86fb25161cf43168d9724da0064195824d05760c4c3d0886124294a2e316885b24da4a2612c8388a50f004c6d98bdf07114a0e94191e0a50b2194941c86124e61ed46688af4a5030e648fd8a70a4ff2abc21c8a9a9b2349f421c8d91155149f654a8db51b0549ee6089190a41f483c5545279885a2a9a93bceaf093a154c3125275885a2aba939c42d155149c6928888ca4df08645424d8b8d121a2c6c5526d802605e2741caaf160e29b454d839b084e3a0a928c87724a149ae5368ca7150949468e986fb24a1499e19b83f707b149462438c11083e189433a923b95d648e66688ae4a3a71c9c24f51c9908633c4688486990d21eac3d28aee90d32bc43da8af88913472492891d3091221a42a98631090e1bec25187310e56208491d52378ce616128f1d1bd159912268e492510912474e240876723aa2c6c1f1862f03a648da244c8690a9e1224928847f090247248f191d30c8a224422580170d1248e2932cc7b2335474e8e4925123c6153c244847f0902121c8e9888b0df6112c00b85850fca341492fd1df0d99474e8e9844b0d12005a244d25109024724434926716a6122490ec2ab0ecd122693391c910d22d4c32586450aa6128c39a87270a0614042a7925108fe120424391e3082e499437d926b24be116c00e801b088e079c41280f1243a0f1c244526b86120c0c8c982e4a4cf21a42a984a30e4e47249288481090e1bec9338ec70c5e191c1f183df00fa2d0c8c99108a4d3161400b5267a3924944240847f0a9e499424381d323a6475458d87cd002d474e21291d2a4cb112c22680170d121f5c2c252638e6a12728f1c1d323c549865778a67232e2a5292fd25f08b6073c0e985e8a4bf111c2f1868324230054908525d8fd6294a92dc6850bc549668ea82ab24af1d8c3b3852b0fe149560e78f2ea4a72a543b78a96a4a3304443448718c3a21c43b04d93803614b46c9524f8c8e01f2926c5a915a1492e55080ff148149263228890a48f46ec2e15245840e026a91cc86d0b0948de2c18016a393472443492390c3a48c491b5243839e072c06980989d072abc54d8af51d0629b2920c553094548fe7448aa9155e485c81b4d8b9cea005c00a80131b1548f637c8d04a3c702840e58d030c5d4726434884d10d2304420f8425090e1bec8e491e3247148ee6828ec5a45e3b1291cc8691822107c00d8d939b2618ba917d1df107d474663d8ad0a393006c6c9886f0c5d364e0cc81cb02f135ee6c98b0490d335ec8e48869084a107c8e88c9d0c4a48e43b088710b06005c917523986222c6c04d4d7ba13647248ea845921364724434886f23aa18a46bd817900ee42943b1886d08b148de0e992369af735ec009523790de116291acab1150e48ce19b8356a4630c443b0522f976625fa90ccb6124321892916c0130af63272915cafd15362bd432b8a6ca45317ac2f185f718c9489e3f78c349ca33944543520d8bca48342f15225954e1eac5555223955a2c246d48a829c232a347088a5ea4432abc5858da915092606000898099230cdc648521f866e1ad47bf521d829a0de40aa4ded950a0cdc6f6521b8146114a90ccd030902027290bcf0914e5428e8518a7ca42b2b4c5618af7242712bc5f852118d06005c0098d60a41f29cc78491a0a41b047c905c4cd0085482623f84d4a40f034409251ff95fa47f63da8af4a3d32aa45568c4915554726415841f239221a424391e90c4a) (ReplayFast.packedGroup 6 0x21ac3b044f389120aec50c9312825f0aec1459205025e498c2a4862d07c220143b2412fa40a122415d828b26264864117812f09e548667d68623241d13ce24391ed0a9243cc90c91ed0c460fb4158875f09e64a2c9165205a626196c14582bb091234c4902926300f201ec2a48c9d1d16026c04e92ff2312328c8a05205845e4c4c14582bb025e1224243920524331ba427952058cb6286490251e3a3da188c907865b07da0aac158807d034248648f1922ca433259400f8ca112fd481664e93110ec147b631683e10ecd478e0e880d28dd31a2c0bb8fc9245913ce4b6896516de255a145c28b25221ba432d822f09e604bc24386fb23a7468c90251ab95f634cc57951a39a0a218485186d1235608643da8a669c0b2bfc6688b0a8dd30a2c11782bb0dd204bc24484870df649dc98b8735054e0f9420b8d8b9a0a46cc935428b89e60aec374812f0912362c7028e8b05160f9469d89d523464762145c2bb091204bc11786e909e6362c702862d02de1ce474583e107de140c28086550e76121c448801901e2196c3398671002a4a7c123918106260a2c8e181e5233946be33991ae9d5f21a44304d8ba3da4c5a279c6e905761224962817509e6362c39a8eaf166a00543ec82ad048e0cac1894d8b89e60aec374822f025e122437d91d310ee4b140b784871b161f6415683e507de108c194831304a64654668930ca3a7122494944f385764b140b781750dd20064117812f0912121c39d87390a02140c279925b2526196c3448675002a0ab41f283ef03ce03c494f919da302463c0a691d31532467456751d3a3c62fe46248a4c8dd308bc15d92190cb6381464e896512e6474c15d92191c0a3274374809b090e1bec43b8d8a8dd348647028c9d0dd14c7632d867326374b6c576531982de108a98bc6250c5215240b7807ca62b10cc54a51d39a6625fa117c2bb091208bc6b980752506474c1598015254305d41f652838e4e1ca494151d3845e474c15d92a1262718942a484a0a623328c4bf52a18cb64a8420f8c9ca543007c4bf899710c1474e6b9848925421f6c2798d2f09a908be8e9822ea61f19cc446530d95f629fc5338a950432268a8f7c57f0b061be28f6c2a707ca105c44546e9890e47b2117c2bb025e121c250849f083e47bc03d872f193a3a2c312822f0dd247b48d1930ba3b2095400a46e98d1247b48ec86e909fd47b68f6899ea61309e4189526fa4de29b2983c09b013a0264913530396061e9458552cda19a2a5a95ec433152549f6578925f880a353a73ecaf91cfa299a907c2b307d946d6342888ca22310cc93e412f982204bc280849e8a9f2c2c57a8ad115fa46d4560412f9046127c412854f0e4e04bc8888888a35f497c3578ae4a223127c2a78727104a47bc24486fb25424a62097c49f0a9e1c9c41286fb025e4a64393888a825f0aec244841f260a4b9424f872f0e4e128429991ef193a209424386fb1ae64a847d68075225625fc3b087670082255c01989231262007c4db85a90f420a64907919113822f2c0978d1d2599153e2a79111235d4abe00a825323b1444624482bb083e1bec2438825193a153c24f92af137e3eb4682850323de2cd495e925b002a0ab41f286250da2082432d83ef002a4764129812706c20d7c8888f4995ca315454d8ad11e92294a980c5cb0316210a957c54f232720944495055933e026c04e8099255d153e25085330576209424f841f193a0d2424386fb25ca4c142a7873520aa464c980520fa41e0e241d992faa6031bec24382bb0692107c4128c9d094214cc97293050a9e127c39a905510fe4c149728c9d0df646c43128673260225cc66889b6a60300548ec8253260216a468293010da246445e5922b004e3344366927d1d9a289c577878b1a3a129c5a553019592297c56590051519439e2198a98a0ab0f2430487411f5a439c4b28033124624c44db89c50d5a31ec2d486d10c7e171c10b88b500d222c440f893720aa22bc6f3454f8576107c982882523de153c64e873b26024bd47d682210caa48dc981530582ea19dc3135303a3b2091c80353018cea18928ecd1d900294bfe3e59188a5fb3eb404e8da98ec24a6c3f842bb857620846d452fba59e0492649c0a319254bd604d809d0132401a8e2c259070136a697d82bb093e1cac39b8731094201e420f8c1125ea122465986fb25fa47146d4922aa5fb20dc1c1885b0c594bee41182ba9b534bec97e8da914fa295c4ec8a70a5fb296c5538ab115562aa43d5916499674a6c8168cb2a5f72ac457b8a6f13b22a7297ad2f510ea0aea97cca6513ca29f297ac2bb093e1cdc43e8aa510464bd297bc9e515094bd65758a631dde29ea979c4a518cd4bc65de8aaca5df1eac66b5247977a491a976c84307ee307c53952eb87ee101453952e9822a3cba973c843107e34443b78bbd15554b963388624a5c71e8466b52e181fe378296fc42d153d4b760c4846ea5b7218457287b515c54b665ef8f2f070d4b5e5558da915014b565548da914fd4b4e068803ea5a33a245524e339c662ac2967c1d10392189a966c31f169540b6295902ca59743e4103502b8a5640aa964c3a3150d47e6338862923f217a2955d2c70cee4aac31452c78a5619cc31252458ec637dc92287f0a58b18a431686891a050f661ec83d3036a0582961ce5f01cd4b065318e7d15cd))) (q (q (ReplayFast.packedGroup 6 0x218496687ab25791d4e434886288f71d4c3a8847b0d6a145c5118de4a1cf439c58452778a623272916d22d16c146768ce8b34a4d72b042578ad0a353111c22280149b17371c6c591a8a4d30fb418981750029498e8ea81d3240936a629684850ec216046d452619f5a0acc103852b0ec60c3c3f8505582ee41545b0525189861212927c6290c4a05bc290807ca0c718c4831524982ee2d8479a83e70c5e47740d292478a96196291dc16f0d2d41fe1f7907ea4733cd490cc00d07cd2c9e593809ca42b1e845dc52058026398a8fec7a11c2d47c63b182ab23db477488351e3871227026a2d1d51a894776321924ea3a747548da51b99afe0fa28dbc0b30bd546d63e78ea49327005c7978992a35f1df459f51a9952a29fc2199260a3472e64122519d8a4e0272851c527002d3e8603d8fa09d8b371c76250558c5e152c20983e707d60c2415b4ee7880e412c4204ec590c6428c6c88f711446279c4d2820f15e9364651389eb1352083c57e469785be108a244c62f02ee0a9c1518043099a33b215dc69d0bc504be0978553065236441948697025e154c3188489090e0aec8b8901f094646e49324ced802e05d431742bb865204bc15d855309461c9c9244501a4ea218a15dc3290d2e04bc28082bb19da4a0c4454ced8aa63b9c240862f0332216c00d8179175a18c424384a30e4e4992280c12f0aa63b9c19486970c62121c20f84a30a021c9c2f18ec723a2191c03e921d245d13ce2f185f119d90ca6097884d0651128663d8ac8865304bc2a98697094614047738631090e0ca42f18f48865304bc2a986971d8e191c03e841f0c62121c37d921d1a0a3b14097855309461cd482a841f09421a5c763864700fa487400e8ee70c62122424386fb233a104c1f282d509e60ca28ced1b723a144462028a82a0ab04bc2a986970946140477385e28653201419444f389e60972815c42d1c653d2692391d09c0b1a7492d4d6598f644aa409cc1f14fd0ca631781750652204c6b280169027166491b432990260ca49344d9ba4a22aba58dc7cb1635365e021803f0bd1364639584a28d2f20ac34b49f595d622265de8aa48d2f22243428696911304bc44489f50c62121c93244f3860e13ca34bc12f0d2e1914448888993ea222409786970c8a154c37d84a30e4e1cd432d848715da20948d1488990ee1a5e4fa812f0c62121c34b8d911b2e1a144444d97a3a22b9c6648ae49b231a5c8da812f0aa61a5c4fa8631090e1bec25187272472474234bc697025d27d64fa812f0c3a40ac94d8361002e1a2c5b5889093eb3044097450387764bea1f0c6830d0e005a1b0c6730cee005a145c28b1b0629fa145cd831c0e299a097c82b025e1204312812f08fe120400d8489090e196c14583e10c5a3a2c11792151b2e064c41291f10a02140c1b08d910d121a1443589f51c0a1be412c8d9a9c0b1cec94f8d9ba33a463c1f891e89b23121c745862d23e20d84448865b0ce619c48ee8d9b0e5e4b5c63c92d486c3196c37d88770e4e0d82651c3ef23e92c4e5618ad315ee126e71a8c2487c30f8433a889307c219d40978481045e0a2c00d862d1b2e01e424386fb09461c9c91d43e19116121c097828b09023a2c117847f0df60f848d8888d0cb619cc00b87d51d0e36421f0c65b090e1bec9428e04851704bc240862d02de0a2c412801b01e208bc745865b08fe0074244848719461a243428675002e21dc58987e7253a1be47a2873f04560c1c18082590a02140c24d919d07c201f2589c8770e721cec24d807d082e0c9c4358b1299473d24448812f08fe1204117905509363d2439c84870cb61cfc7458673002e093c8ee8ca30df13ee615b830706161be27a4c12f20aa01ec240828b045e11fc00e84891e92213c4028fb90df1415609784810c5a05bc1458e8b091201f4251841707ca0a8c00b867311221c9c7a4c12f090208bc14588850cb64c6a6c5c86110ca1ed495e43618e6a474a145c12f090208bc37d828b253204bc240862d02de08bc14586850cea3a2c34480170cb611fc24487d91e8a362c393872900aa1be41838259230218041f2882706c20fbc0a68f489b17196c24386fb1a0a1b441048d8b0936415456885a924e1415666890549b1701f4151832905ca104c41344f386020b921f0c3ef05c90a2e0978481045e18b40b78e8b0cb6122424383e109e6362c24d873f104e44c414591dc9b171bec24391af002e122403e82a3104e104c1f246e985460f92145c865051631e496644f387c204bc240822f0cb6121c75791dc87c304bc240822f1d1618b424484f31b16204440284810c5a0f84745865b090e1bec4468673002e0c4c12c86e89b1713cc393880508fe007424483e5094601ec15b83070df113ce408880502de196c24484870df644441f084f30826126c446931d0ce2005c82a8313046233448d444f38df6121c40888050912196c4468d8b09e619cc00b91e1849a0c4a888c489090e1bec8d883e50cb6121c37d91110936223433891fd20a9444603e82a3261e005a82acabb15de323c5654b1385464c2417246e98dd246c250cc39916251ba68f0911117422a6a279ce0523c2218495e87b505172e8454a422f9d1640b494d8016825f20ac145822f05761224989812f09e6121c8f6854921e648648f186e920a913ce117812f05164c4c81684f31b52) (ReplayFast.packedGroup 6 0x46cc4718927062e10d4236886303ba0be41388133826604c42e38dd32069128624c863d09410d1e0a1873d068e29b453193250df6129c7de8a03138e261432d86090732395452c931f209a2f3c8d98a5ea64b280c4e389850fe61bec3049177894e3ef40498e55263e22e45a48bcf121e2c7419281b108d941362f68bd7024245dc404904c868f0d1c446504d8bc6179426384c3023e4a346cb4e458812210a1a3c73d0b421ab432d81430df60ca4722834926524c94826933326620eac1a3533384721f041405331884a49d4759c41321c50d1e3569321173e196c91f93310bda0d1c7598a9aa6632b443338ad123a219a47cc8b4aa3a312648e8932f8a8a1b321a3cbcf2642196c30485cd0bda405c2f18bfd14a6129481386e1068e11b2992c3ab20ff02b4055932508d941367de86fb094e32943569321173e182498f8bcf23664c6c81383ab0df61ab49908609209a41fa996c2ab00f941fe65286fb0d5a4c845cf84df012611b42348b4911620fdc493907f1bf2207c46280bf000e12e437082610d9e4cae41e85c4a6531e4429293278c861562992c0ad01561094216846f141e0fbc1f28d3107ce0aac0bb91dd20ce24c2058c4090162210a7dec7891f7a435a722c6fb0d5a4c845cf87410fe63b44722932384162a12722c6fb0d5a3914990c03b00721b82722c609194a4c7c5e786ad20be129c5cf865b09be4c6c8d990270376391453b8dc7209a4c82722c6ad20be32945cf821900de1b445a488b1116a1244493907f1bf2391444e5321973e1ab42f693211a9a1b82990c20f08da29c41329017027628f298fc6ad20be129c5cf885f037a0a0436e80390ad64c6a768ca07074a3b4298dd1b317f9327e5a991068ca710d4431440d8a4a15621e5c31d0ca50d1e132929080df103403741438df6050c1e5834726350ca637d8487193e0ca298dca6715de3414412931a85ab0b5451a531b95fa219443087c117ee26a44f58a27194a417c822c09320890d1e1e58aef0286341439e8825068d48fe82589d0868f2bf453386fb068d3ace11d86e106e6129407a85e8868f129c652865b135227ac513834920be0d1c1c5839b075e2a54526923f179e46cc7598acaa47f26a44f58a27084a217c6f486dd159615ac8d9434789be0d1a8d9c669163a2d24762c63f1f2a210a1a3d05f094e32944d489eb144e18240498ec500d22d245e7892d163a41343348acb068e41fe004823509721b8282fc4990f121b321a3ca95179e024c4d489eb144e22945a488b1163a37e481381bb103e11a457283f7202e0d1c52680bf026d413611d86e106e6174c0dd8bfc9d8b26a44f58a2710be1b747628f171c17126431e8c7a8797050c37d83cb14ca382c82689a513ce288c81b8cd119e2315410b8541031e417a705cd050df61824705904d904a2bd2705c775134a288c81b8cd119e23154166820d0a82063c45c8069120a24dc3ab8b750eaa1ef41fb829c8eaf159c7d743cb8286341439e84df0df61ed41e588611406271c32bc7b522fa319c7b88c3f0ad610d40de8091118223e4494824108f207e440f45cfa06e33446788c5518ce129c7b882cd0a82063c78b43cb9a0a137c4128f7118ce1ed48be8235047608e443083490cb618241e5881314650f2e0de856b0072320446088ff125211e440f83cb0cae019c14e8e0a88f315ac2e7847909710f2e1e483cb18aa49d232bc91511fe1d5a0a1cd050fe61bec0a1883b0cae289c4f589a915de29fc533820b84320e9436884911ede150c052904d0f7e082c21b907e84170e9445e89550f1a018c86f833b041541fe825878d12aa256c45e88b9204e100c234504d84320e943688491014a3ac436e86df10c2218c2b581bd1902355c71e8e448caf050c32b8d8a83cb07040c9c19303c9362e4428ae28caf1bec6318f7105ee1ed44308c670ad600e46e38d050c122e7c6c58a0714ae320432b8eb1085a314447f89151c7a207c3abc911000e145c3a787570ef23cca6c5c2f7037a15ac01c87e91b16280c45e80910866314445888f901ca00441204d8b8fd20bdc2b58ed1085a3dbc10c8d8a9d8b218436e8863093b15ac0de8bfc8287341437d86091d8a050c5198af515fa49d4536849d23fe2a146318c6724de0f2421a87e91ede15ac6c5cc810da21ddc47f891508e63ccc28b8b6c914f196c409ccf120c62dd20a1c6fb1b8e204c98d87b51d8a10946828143247e31543ba907e82871bec6e38813263618244538ec5084a1cf42d08d8b18c6319c11884a507020e241e381432099204e6828a7f14ce204c8d9840504324c762e0835ca6372dcc53e4d8b90120ca2453cec51a0a362c2169315257a48ac8d984a7206e217c3ba8c6318ce33c462a84730a820b340f78b750ea215ac453829ca62f03d409d5313823e130c021531195e2318c57c4a3b87560eb451d52fb99ae29ca6dbc38b25f636da986d30d0c494c3e33b8628a61b14443a74111822200fa280cb030f561402984c76b1f194bee0778364a5331adc36e52579fde4a64129925689f717ac27d85e4a5ab066431752c587f63e2c3b59056a53b497c539529b82da18a2945c8c7127e4a2a82bc3d310c60a6482b529183764a4294cc2051fdd4a4e1fd833707a54a460d8813aa51713b4277853b0b21303e0c68189181d4a160de8d56a50718c49764de590ca)) (q (ReplayFast.packedGroup 6 0x153e17b81ef0ad63c5c2a78e76a2ef0af4682825f0fe618248bb82bd0c124c6e1a48d0504be4724962d2c51db630b45098ab90b9e2aea962c63f20be1dd441e8a2713522bbc55d8aa9116222d498f84a7170a23f44778ef5043a0d0c1e94f8385ee07bc78b8c810a9f38f48c8449d8c123e0c4fb8a3315ea2bf42a785cd18c6319c7b882f709393e0e15e8d0504be18247c191779f4a45dc8f888410d9e1b341a685bb103d47c63ba8789107a289c4d48abb092e18fc5fc8b49236722ac49d8049202545de53e8a7f140e4c7c7b84fa599e2210c55d8a7f170a125c1a985ca9f0701ec32d825f0c12104411282e5054e0a8c73f863116c218a4312817521463dee04e85309cff33c451389eb13522bbc55d84970b9603541b2838b22ed07ee40481fa883b3e0c93641fb883a04bc8f8874102861cd412f87f30df607ec4da89f715ea2b0455786ad18e63fa41678e7f06920cdc1098959103e37e42a289550f1939fe7f48aeb15822bd43568c73059e28cc4da87410fe61824994934700fa15140be895c83f747c420e83d70cb6050c39a825f0df607ec7bd8fa50c622a9473f860915c6287c8d983371e3e4c7c9624f7b87ae04bc32d932923ba01f494d865b0c124c6c7bd926ca6371fcc37d93249cff18a4312816d1cfd49b681e91fda4da00528d9cae3156e268450f89e3137e1ab47de849703da30b45c2878b043a3d9c4789133a32222e24e2c1130c0e178a1ebc01d226507ee8f88143083a22341a4812f0cb61cd412f86fb2652477403e906723fa4a6c32d91dd20ce04bc994807d0e6a1bec0fd83d7100a40f4833812f26524a3493d908a87af2594019896f1262248c4e284970d5a3ef425386670da2435c16791b283f705f48ee90670e824b9496386292066055c2168f8d07ee395466b878907ae0f543d082f503f60a7c94689051262248c45c526d8f9e4a328fec17d0cb62a7c4c88a0f154e125c3568fbd0da2435c16788b911e208740f6929b12a13e965528cbd14f5107644691f10cb64c6c20e8aaf20ce4d3466b91fd136d107698d91f102863e9403b865b083a18a49638173266a49b220ec65b20ce0cb43f986fb0c12097c20e9351264b4c944b25351843e0aa41724fa58cb6419c19687f30df61824112934d1f4a4d3e4028e16a69b18a4963817300264cd687492a69f4b097c01e8965006624c449180411f4a45da98dc2bd23e21d040a1873504be1fcc37d863126364a0c4acc9b513ee2bd45608a850d5a125c63985c3042616bc2d6889d1bf228344ac88a90b961e340719334a697012427853498a5a0b6298dc6090df6050c12f873523e20af41a49347263614b45b55347936a27dc5198af515822abc356849718e631ec2e1881d1ece07bc0f8828110be15bc3e083db036e2ff298dc225065a01dc15e865b0c1232ec17282a9054a4cfc9a0862f0a56004c0d4931b268b2ef4553531ba6861ab499084a7173e20fc3c484971dfa4c6c98f8bcea6872ef454f534182e640f4936533f977a25428f8c80923e13fa657a8fe915814c8e2928fac902304bc994881126453f6e9248fdb00254cf68c285250ecd4cee296903d23a633b299cc07d0826068c1b251f1a3e2223299bc16f0c5d46168c2807ca66b012429f84f0a6630b9481d8209043e31cc4b753298b3e4ca2453c411065a229a8f8c65b100a47c2992c96d0066248c49889b7074645da991c41323da229e155822505c9050e4048143114e26164428ae8914f050c4c291ab15e62bec3da88a7160d4c760708136930b26144135251886a411291fc7bf096e1b724c2c14315e6261439e4e6384620e024c2ca6b1cc6261483fcd9f155926164c2888ca0b7111c2229204930b16844a58eb3130a19cc9314e639cc616744a58ae89cc72c1c574865b130a2ab4978863f0c7a0fdc2168741145e27cc4d88bcf10c61f0465288b91692241458e81b707ae416c1ea4985882626145b090670c4a267c29582b323a60fac0ba8e62930b47741558b4320760fac4cf86211f590d1e2969250841702ac056846c8287050c39e8347041629944c2878f025e41fc4428865084a20947448ffb154d26164c2859d12962b8a4c2caf50df60eac6cf8aa710ca109487183ef082621044218a7d1cda086498e86d08417050c10589849ccb004c732518d8abe1b7283fc78f0a4a167432485589ff7438c6af918c930b0d1c7fd8a6d1406271c4c288610f7e1f0472a915f10c93fee44683ab02861cf42d0894b068e1bec83f8671247e02a40568a1704e216a47fd8860a47f1fcc3569321173e1d044329325194a4c8a83fc1430e7a0d1c83f86fb0d5a4c845cf85a112961d043f99331194a4c8c91f53318df616844a587f3264b4ccc3569321173e1d045fb886522be4c8e9989322a2bf3ef4822434782860d1c442820b15c53b463c78c9f0556105c81e8d4522be0faa105c88514c61bec1058dd3904a3b42105c8850fe61bec3569321173e20ec3a0820b104a29ea250cd5f16a50d1e0a1873d068e299457a84a115c50bb6712886305da0bdc13644a1875612824a5c791025e4ca2250c9a513ce288c32d874109be1fcc37d86090126395425085cd209a2a4c95e8863179e4c940458d590cd6206c6e9894aa64b2ff43e1844112c2206c6e9d05f1691128672a8093134a279c5118ac90cce19a42d484a11692) (ReplayFast.packedGroup 6 0x18fc458892f1bf6225466888ae9cef37e48b98894845308a4101933c9bf712442dd881f068a0d0c44a43d987b2050c5fdc88515d92766153822322110f660a189d917f60f6260dc23122f92fee5fd880916160fbc62a8aff20ce2d844bf82b322bd2fee7e38b0a93b32fec1ecc14316162ac47c6878b0f1236741fb8c5515ee1ab458489fb137228dc3048093116222d457688d911de276439e8ac304be125c63983d91cfe08721ecc005068607c41ec49d9925e1ab44fd89b90df6182439a8a6f13b22a748268ad31c6a3dfc5c883450686146c44a8491096a11f25fdc14317f639dc0a18dfb16163674420818f080e2bdc6fd8b0b07921ab44dc8a370df6182431e88b111fa24bc60d8aff0d5a29bc3dc8efc98372c2c6ce86fb0e6a306c5614efd961618f457f8d9d0d5a46c424885bb1bbe1b3c0f9829d0ea21d543db85169cef2d84833897f056634c41f581cb02de32ac9364bfb961618c46fd8bbd17f62ac26fdcb0b1b3a20fa5fdc63116162fec2ab87931956066460f8a87230a1d743174bfb9bf64cec77e926d1cee25fc2958bfa9e470aac1f54efd82ea0f9c1f581cf056625fc069862f0346491a73bd26d228225fc158903a9bf7191c8ee8cab1bf60aac3e687cf228205d41f54dfb85564cec70b903b12fd3706854816f1b170c241f3441d802e3c8a160ccab0f9e37020fdcdfb103d050e0fd8d8b03f610740a18d33110a2b920a1c1fb02861074682873504be1bec3048e77110a0b02768c4971df939de4428ab6930b3ccc62042c1a642125c77e8ae50f6a0b022a7c8ab269510760fd8985083a153c83f878f025e3b4424e878f21e6438c81e92628a9f050c20e898503f641fc2a78c9e883b26140fd8e7708393b465a9861d243939de73b88851f9d39de73b878f025e2194212849d1ff539de5a9861d10c21e8416c441d930a07ec0a1841d1da239da8afc8050ec5107639a8885083a3f3e6cf8aa4883b1ab420e498583f63f3c4c2454f865a1e3c99d84170a9d3f3e0fd8fcf028544ce1f883a308cd3f3e37d873522be362c44286fb0e6a3f3c8995177954a0cdc53d5133a2662adc9098ac69f9f221439a86fb0c623f3c6108ab6a2bf362c35693210b9a18244428fcf2266218c36e8281037a0bdc2b5915ea267196c412862902ae1ab420e885f154a324453d4fcf956e196c356841d26422e7c318913310c61b7414081bd05ee15ac24b8c731dfa170c0f78fcea2bf287c5fe513396a60cb431886ad26421e3c304885f0ade1f045528a1f17fa125c63981b70b86082440e83d507b60fbc844504582ae3242408c6d10a861e3220ec78f2676327c20b832d05564cc20fdc1fb102210748d54fe98312285220ec81103f6050c39a86fb0839309e3c586cf059a210220ecfe91a0a107455c8c2715dd3fa68ff8860883b3414430886517ee1ed43e08a2713d626a420e8aba893b149424e4f838166178a4a5c0af0152285c25784ee902307ec0a1881115e62c1c37d8735157e1ab45fb8497170a417c36682cf145e27cc4d8886110ca1f0482248118e8207ec0a187350fe61bec408894b1446269455c8af514fa3c7c037886110ca0bec24a88b112be1f0c4acc56d0ac613a224ac495103202524a5c7410e6a097c3f986fb0d5a252c4da89f714662b047f48a85092e31cc10d821312b215143c6895512b637e4899494b8d5a1cd437d84a717ee21944a593211f053e96048818922b93e0e5cf86ad092e31cc6168efd059e457a73fc06f042622c46fc881f06a2171a4a5ca751426275c4ca8f1f22bd20460fd8811129649d4432494b902207ec4a58e77a4f221924a5c1fb0df61ab44a58bf71cee2e7c2539321143e2194356841d883a30b273bc94b102207ec0a187350df6229c73f807d02fa2fdc43088650f821ab424b8c73004e3ef46168efd26421e2c6ee8e769cff0af45fb886110ca1f046cf8e779322274c507915e929720440fd81430e6a367c54f48a78b3e252a408c1430b9e07ec43088650f4210947598079231110763c5915e83f7050c39a86fb03f62afc20e8afb160e125c668441d901207ec4088ae90cb6229c1eb812f23ba1072453c1fb10222c1c574865b155a3224833934d133e4b8c70b481183f62c1c32d881115d220248f68a83114e307a629c5cb0b86039462948a7a67618c45b0934f133d2046404814303f6196c4088ae88b9f1e4c453454f855640ec9a8899e883b4ca403e841d2536267a160cc6318ce3dc417b856b190212a40de88c111fe24545cc8c4103ee090421c8f330ef20b04367449d901e15620fdc80903f634140a187350df6182424e85cf1cee26d44fb8a3315ea2bf45608aaf1fd2318c6338f7118e6125c62887790a9d39de682825f0fe639dc1a48d0504be39fc81b8c5519e20b349624e7f9a0a2aec6398c2d059e4c6a2e7c1fb1a0a050c39a825f0fe61bec2e789b513ee28cc57a8afd15823fa46318c671ee231cc24b8c510ef23e0a2e7c5cf1cef3e948bb8abb14fe30b478f91f08b9f39dc5718ae51342287c2e74e778692182473b863f1cfe45de3ba8edb185a284c2e78ab89cff417c32d91dd16c2289c4d48abb18e630b416788b511de08740f6924f12e539de678884315760fbc63982091cfd127668287f3057a0cb424e9177136a27dc5198af515fa2b045578c73092e31446318c671ee2)))) (q (q (ReplayFast.packedGroup 6 0x12e419d89d5873210c466746578d5a195a2cdc02d0e72126c8b9802b0ed61e540be859b09be1bec4ea83478f562e7c5c190d71dae1fec4e4821b0a760d1a4eac83b0df6182451589ad13de2e0c86b8859843612644be80691886387a2cdca811ca6262450384df0df61ab436790d70ffa1fec4e48499058e0d1e2af8eca850b18c45a986450f2e3414142825f068e29ea015c0e9005a1cec12f87390df600ac682886923322164578859b15dd216642c88908caf137c32b485989be195c434859b149a27245f584a508f22b2c91f85a9197227ac5138869209a0d9c5fd44798ce235b21ecca810b3629fa1a3c8690cae2e7c76b932113920d1c1d380e3185e004471e8edf124e11e21a3d07f149900ae09780e922e6126c0168739005629f452583a7050a0d1c5648891081a2efc2d483d9154e0cdc6ea86c519310f6687990e323aa426c8168c4c868f00b439c849b01d200ac1a382858c8a2b8a015c6fb005a1ce439d825f093645cc074812f23322164015840d112100ae44886ad264200ac1f790f3050a1eac5f58ed725f6335c55091bb23ae262c91f833517f50a161428a8080571ab49908b9f1b5240b495584dd0d320f6411687ab13923b5c97d83a710c2415c2b58aa12162262c6188bbf0ba6038c17388bd0a82037c015422d845a2a0234ccda9255640b48718d4524b200549168c9f007a1a6434d850690b300b439c919901d20d1e4488193825e0d1c20686710bda4aac31481930d5613dc2f14853855640ea2cdccfd18f2144462d419582ee0272074c0e9032a2ba2074c02d032a2c040748afb15e621a439c873b009e126c32285fb19ae3dc4556842521ce405c19383e521e6166c429812f0ab2457c283432785322de20cac02d1122126c322802d01d221a4682873909be1cec12f86fb0cae0654577876d10c2196c98641958df600b439d825f0e72137c8b980e91a0a195c2fd849b0c8a013c4e489d5094a1aa434d86290bc6350c0aa814d076e4602074c49b005a1ce40748af316020654193889088371eac20d432790a619143d5812f081a43cc20d4195805a03a4448802d16022bcc3d5849b0c8a06543ca8797064e106e66b8aac864f05bc88386730cee4814146c2b107d5065624d864522e62a0c0168739025e10346d492c7255648146a29057155903a6016889101d2126c42c802d0e7217ec19380e907de466439d804f22e6126c37d8609025e10348798a310f560a3420d81e3034205540a683b701ea335c5398195151128c651189e714fa49e455383a31d390a363d586ad05ba0b7c5cf8ed717d6272411884a5051a47e41db8cd714e62a84544923f096a10cc5b388ae864f03a48cc9173093600b439c8af115021ab4194889110a60a1620690f3045b415c55540e9805a03a44484195886622ba074d19922e6126c01687390e760a140ca822d03c603a43b58327146229f493c8aa707460fc419b835701aa38840d34a31805a1ce42fd873b009e1eac37d87fb0b0e2752193c1e300ee01e42fd804f220e196c33886730cee0c9c1db8de493ab1bec35687ab065228c2193c1531fea3cbc22290e281d308b40f180790bf6013c0978da9258e4aac19380e9076e275453e9057154d27563d587f199ae2ec454440e982a6055479780e9019a0abc922432780f237048718f2f1632116a116c795025e36a49638cb30a4a01f4955832705ca0a6415582a51cde43d48584195805a1cec24d917323320a1439c85fb009e1bec10489d504f20a1c854807703c608b40aa80d5231606543b58b8314fa2a9c1d183f1246506560f18155032a01dc3b18767211615f43f890330ce244fc7428ff4a15308243ca8b43196640b486285250f421fc403e8d4523aa0af410f838101364a047b980b925763b5c66b89d3154e29cc54486ad1706438436884911a6a2272142c83b0df6182451589ef15e22a0435683a306520a14854807902fa46ac3b586cf21ae086c8d88aab085a0fc466b8d9f179e22fa8d8c1e300ee05f44d68a2b0c1205bc88381a70ce2035456684991cfe31c28d5cda9205a415c9558aab24c2351490050a98f2a32cc82b8525155601f4155832705c90a1654086fb04122754142889f17062aac3b5903b1686007c8549351264601f24bbc3a314f90c9e3cb8977064e43143b3857d0fe143d61f8833721e9415e21683f1066e415a8ccc49b0c8a44228b9c8250935457e28e852109b935a62fd83bd01de078c6b4440d8b36103232bc869145627bc5788af90cae2182884c02d112141fe32b8d32a09b4c543a94fdf9082024c40f8407116a07cc477821c9f9f0d443684fc789c22b9a77ec5c10d9939fe0348c43928e19025fdc863103e0bdc0fc8fde915f0e4c62148a78566081a24dc02d11150f6652092ef149d0b0647289ec82872b342708ad0805b050c5fd888d005a050c1ec873515862bdc3388ad30cb6126a016c143005a2ac458583d90df60fdc42188410f162bb43388ad315622bdc4fd89b9146e182471a88ae805b050c1ec8af715da2c2c3398677228219c45698a6f0cb61ab437d8e351906175425a8e7f114e00b420982c0805b417c5378b09075627ec4dc8a37150e466460f85c1005939fe356905f13f626e451b8d9d0126207c061802e8583229c15883eb230a188c0b782c09bf739dc45848af8d5a207c1a1834520be) (q (ReplayFast.packedGroup 6 0x2e7c6db44f7805632cc5af819f0e76097c37d887309ee37ea708c1c5039e054a6fdc8730d5a2e7c6d4863120ce38446d9844f1b6f37ec6d48aab166236da708cda90c6242626fdc897197136de3568aab141e3e7c5e6861d21ad36ce8588ccf1f1913de0cf8739005617b41e284fb24b63cbc27b844f1b6618c46d44db38c521aac42d81e318c936a641f884307ee3e7a6cbc629039213ea667c013002a3d4265cd1bf20f62a5a13fc21f040e09fc9a84bfb839621ca5afc19f0e76097c39c86fb0c12156c5fd8d0523be32cc65c8b5f0f42333c5818af515fa316c8cf8b4716f2064c8e88cfd06ce3ebc0fb824111f624da667c19f17f635925afc19f0e7232cc2ca8bfb23be341437d8ccf16062bd457e87a319fa32bc2888b5e9acb477c6828ccf999e18942888cd110820fdc5534cd1908234443a787a31f1a2aaa667c631239132e62638d6c9967067c4494c5b955e2b448438a9a988746945814bfb805614ac3f0819f17f627b461ec5570c492fee295802b0fc21d825abcad118622a1258cc44d2492026251ac1bb124128c62a5862e93b314ac4ab92d5166d271620889d892cb32a45354957995640f20cfc02b10fe067c574494787ee3e341e9876b1cf521c61a18dfa900b288c4a58a128c3b15042dd8fde833f18740cf8d0500561bec304887710fe20144378a1f15ca2bac42cccf119a231543ba9037005215041f7818f059a0f944588299125e1d447d88754900b00ac43f861d033e3414572802b10fe21dc575802b100a405443f86fb19a233c4014854115220e64678863118aa1bec81b82cd031e0fbc3ba83c9102618942888755053207c417a829d07ca2414212820b11711a665978a7a8caf1b841b5881e878b1a140e781cb078a18ba30ec19f005621dc43f8601893a2baa2cdc5c10da112765528d8f15c90f5e948804706490f1627d91b685d7112c6d1809a8453004c00b8228856b0ad40bc422f8a5a08ba144c877104d067e0158877033e209a114d33f136d067e404819f05d600ac3e58229051201e403b83d70ec60f144df80ed056a26fc31480d30cb61a1407a8c83158d0f16936868b24f618a2144c229033e0bac01592ff0f96385c81e8761255214b44df934100261a2c3144229833e0bac01587cb045201e403b816f1d6646147e4844d0ec20acc916852d137d08a60cf802b0f9608a41559186845304bc24e807c833f00ac43b82eb1f4218c401582290e7a067c303828907ae40f426b925b158e31ec24b934315810a267d0859b00f206640d290e3230a3f245f3844d056640f44388993002e25ac62680131e1a44ac07f8f0712dd067e7d083bd078a0f5c2cd81a3034a067c1b28221051205540a58601081b044c01f43c5877a3e842cd80790332068c0d2819f21c64ce47e4844d051205540a5903d10e218042ef89c51b6508a61758fa100561f2c39a840d0452195c0d181a5207a1d8c3b08a350c3a0d941e2901f239a4292114c7351f4200ac114865700f206640d2933917ce0f1232bcfa125fe00aa206c73505d63e84318802b0f961bec20687630ec24bfc51a861d02fa068c0d28365203e0e2c1d9842523aa42947418ed503da4d1427d8f491c2231c410586ad173e4c8482f84911e862ef445a8a5b1512227405f8b568b373e8497f440d8e6a0bac7d082290c6200ac3e591d3207a1d8c3b092ff05661874296862102fa068c0d29219202a10347ed8425089a36dc78689b71aca259401989231262255c5ab8ca50932124485a449b90de43ac317440d8d0a17d46cb811309f50bae43f802a83271ebc14082eb0ff901763c088b100220d646fc86cb0b8d00ae0159108805b03744be402b80562bdc0168b051612126c39c873b04be017457f87a30eda1ab44fd8a3709be1bec4128a87167631248be87fb0426126424887fd195e0c6c2af858f127223cc49288bd04823fb425c405d80562bdc356802d161227ec51b849b0e721bec02e876b0f2a05f48b98a87050a0cec80c405d904a2a1c964805d14aa064c0718ab107e248d202ecb0515ee209454392c913f626e451b883b0df61824094805d15620cdc1f8889f1c2a437c91a80dd050a25f43c08b4900d2238c4a3864118f62b4c80b8a9d187a3f741ecc1ad03b9064e322812f081a064c87986991b5240b426e405d8c8a04bc20690f30d32438c6d4902d2556351422d901709b900ae015802d09362c0402e83d91121106e40e8e1287b3191457d8c7915f62bcc3d5865b0c4a0d1e2888cfc850b1ab45c1897d0d9903a62d48dd480bb44240158af3005a2c048b98a8301d2126c02e8797050a2b3c3ca817d0ed6294451789b110761bec30486ad0d9a12641d080e3186226cc73f42858ce2327c20d405d893619140158af3005a1ab48b98a8301d21ce4097840d03262b3c2d48da9205a4aac90291d51ff63754556402b805a1bec304802b0ed601744f38af1050a34144348aef0d9a1fec3fe8cfd18f2218c29d8baf1ea63ebc48a899a850b126c02e802d00561bec8b980e915e21e540be8a7d149626944f38a230ed620ec30483a701c60a1440c881b20d10a1659d88590d99017637d802d0e72126c8b980e90e76137c01582850b3621a41ec876b04be195c356834700ae01740328b8321ae1ff43fd932113922fac10982eb0abe163c239893911e6249444a88bd0482) (ReplayFast.packedGroup 6 0x41369238aa681d3481c90d867501d22ac44418aaf110e4132074d207243619d432d80e91b3e2b4a931cee914a9486e90d86ad15c5496e410888ea48f367c57b52358b7a0d5a4b7c013002e00544b75233874228fa90dcaa51baa48662d48ac6968318c48ee85c51c3e0af45a05207a40e08b43568af2a42715bc2b087fe9ae317ec2d08d70a40f08b48fccaad066e3dfc56751f1885632428ebc0e50b8947463c1821b170500be381802ea25b113c896511f8e46447a8b1c1d322c5442e2d5910a81970cec065502b8fe640aa02ec78300b922fe2b788be805f3b6c0174f2b815e3caa8c0c43323013f6e0bb8fda9e0702b478149cd9db627320c9c6fd03253d9e0138f6689e713442795179813e481a803c017200d44b63f3912ca2c7027c8b1500f8eba403a6f7c68d1bdd01ae159806aa09f1bfc253470f8e1e413a679c34919e5333e00b8cce93b31a244ec50bd8e064cca3dcc6b50f7142363889178a1131c4c846506b8d0a42f2065c5af01950bae3f182eaa0571b5c8444d939b26419a6d8c2591b611d5e1e4902a8a6b14d43ab4faf814641aa4d7c5351f5d120624089ae8def0b8c37b51b7815602b423751b18f5e263c36f51ab8f5a2c72116c82104594696682881ea0fb179483e85eaa33f17cc2f293130bc540168028ae2a27f2a1c5858ab1227e295262ec5b518b93f0e2ff8fc2a30f163c4004a3d871a0e5c51e515f87e20cdc77450579d6621ca116c22d15ea457c82b8b0b110e140282bc87d22bd08b68c3915f045a2a9c43e905698b30cf41cb8c58845b457c8c3887d10460fdc8fa8f8d0ed61dfc1168b04a30f221c8afd1871e1e457a8c3c823230d466666a8a40a30f461c5738b3114f5461e43d915e9f8f2bac5718fc715d9457e57589a113c6287c5528aed085a457c4118a7b22e6292472d8a9123030e3410751738742083a8afcae30d5a2a9456385a91046375453d5109a2122a1a8a8c703206d44fe19b8cd4a213335452a50f795a230c4529500595da298c5729005152143d653b8a5f1dca2b2a875c76d14fd43866918a56a17f3a2455340b58eda02d285dd165159542d67978013238542be85784e121123e7456150af960a2af44348f9ca1572b04568921321532c0c3d58b0aa1331a8c0a74b5796ae294a845c5570f3d422643487a315fd41fe00a9200a0d3125c5615057956241362708aaaa05b40b42f24173905605ca816c5e301660ad2765cabb0f6a2b0a70bc6430a3a189215ac625217618ba0b9c173033e0ad45808afb0eda2bcc765902c856b385c41282b4a03f419c9528628856b05cc15a802b0fc61f84902819f0e762ab45418ecb0c52426c0ab81c920822a642138c90805b039401642b5833e05cc58082b515f61db4579901f205b18942888b66a03f05cc0cf8b01155a0ad44268afb0eda40667c68b06856b0ad470b4fdd91fa3bd2765c84d1c2f05cc0cf8b01160e1dfc143cf8d155905ce015828710f205ca6cbcaf1237e385c57c47398afa14c215ccacb16b629320b9c19f02e60ae43d08fdd0c4a14445728cfd15cd0ae60cf873902e60a1c01586fb104a21cc4269091213618a4312815705723acc7658d9707e22a92765c4fb10b6034403c90c3098614c215cc02b050e213431285110c5221cc84d88252122067c0b98d050e723a7485182b9154a2b946ea85a91d950ae684884fb023e0df442d803f00ee0ae4103820915ca227c7efc97b15553ec61cc8a949d972b3467e8ac90f462b326cbd2811ee63b2c53991e91b2e17041ab4ecb9ee63b2a759c0a124353a7622788729b2f274c5538aab141e2aa4539876d1c3e384c142427f8f4633f20b9c19f0e7600ac7d887e30fc2067c39c8287104a3f7431490670c4a055c29287590ebe3f7c7b98d9704fe213c0b9427f9cde3acc648417382d205cc03e827f0131365e8588d971d393f7e7ef8df71e5e21b41c44fdfa13607248204fdd909a0a1a765cecb07a9240e233846905d206ac4814fb1850e0ad60158873109a212c74d862920ce2cdc84d87630a4a4ad494682b49ea315049974f498d5a29f276fc33b1efd3b2e74e842715263a145464eb3884e3c3274ecaa715423a163568f7e90e312444384e7b866e227c1f8913304120f4c18a90889c430fc45404e17a1ee2a026fdc3b3024937b62c0857d090a02726dbc0a1013e1fb26d9c5f10245366647181dc9aef2d7c8ee86249acb1f846bb4cb3a3ba40cc3124c6b8b0242fa5cfc0d118d618bc2a5862896cf1ad46cc4b5f8a560b6227bc52b13d90f1625a8b66850f0a1c57a86ad005632cc557819f16be1cec39c86fb078a2b448e885a9172216a457a86ad155e28cc4fb89b51606097c30484f70f4221b436e86df096a08c46808a9b173e1fb46ea912515092e7e3f18b9f1ce9340619e90ae973f45445298381076237b227bc6ad146627dc4da8873084a13dc54d833d073242ac7cc8009092231ec95190df1cfd13de8b3844f1ce90f1657a86fb0bda496c2f284a501ea1b743d08873084a0f1473a844f15360cf46804287833e13dc1438d6489ef2bc444b8aa6850f00ac6598b5f033e1ce439d84f710da1e8412f86fb1b6e0a1c5cf43299906144c33642878fc61e8437d86ad05020ca436e8231094a27746d9838120824554143803f040e1d7c15491dd259d36de37d85ed24b612945f84b9f8d5a))) (q (q (ReplayFast.packedGroup 6 0x2aac2708aae97530ee45d48be1070542862d48a8ca07b109427b87a110c640f2845d1dd10a634c46f6414382862b224bfca4b09c2293a035cb610c4a4b1c8838ded002a01ac6a282df24c125b64b689b71382248c0198931230225fa824c52d20ce477437b921c9bdb4bd429690670c86128c4f689dd1bda136a81ecaf715a63e9c561500d877630ea802d02708d13a2692c82ab0dee0faa71ccaf51e7e38e272dca9d248e2a4a71cd0ab15e937066c581752492483c04c4d8b813e028496241a182ea111c79a91dd261d03c60d080f110f61a1471c4d618efe2c121c8c39106d9324e4d489eb144e2d2a4dfc043007e17aa4c9d0d507c905561c88c9881e303c44108dad1046264c0aa91c71d1242fc54486ad241505560d080f1045a196c4118821132605547b98dad0d0e1a0c92d83bf137e341424e8ae3161649d454d8e7520920e341b6832b1ac126fe4df8c929ac308c485049bf965e4bb43b58631154a49b41178757252626fc14c90e90ec5324e6c68b0a9327208c07892d1104236b40d080f1045a1a1c34183b9132609341c0860113262bac80691d49327116496c48338656093414a473395ea1ab499d41559b1a44fa078d25b034203c44108dad10461ccc0aa86830d0e20cc32d819c906720cc58541558e66208441181a102aa17cc078925b1b824012399c821104636b492d8155034217cc9558733242237021f0cd8b07d50556078925b034220846d6882307c2055486791f282ab05544c9865b0d061a1c0ce8833a3d645021f0c0f124b6068472d83e110462084940800e87c3208c41081a113261a0c343873324220f8400a80131066422a399c4452369003e5298a8514da003c560419d97422a420aacac1092e4652078d25b03421ccc4118155033a20842ee8b0b153a358488486830d0e03c20cec1550342496c3998823104217746499343161505560d0925b0e66208c81e88210bba3584341868722e603c62f98823077e013c85a832b033a428469c8155060e044c8c580f09ac320842f98823263639e42f185e5077e4a5426181131e5e358419582472141474e3ba8a7ea07b068492d8733104620842ee8c9322e537066e08e790bca4a547974c93904217cc41183bf009e324c6e08e79252a42d2649c04f0d061a1c85a91b506562f8485045dd8be60ee42ee8c931d7239e4687c1211e5d1cce411925b11021ccc57b8ac31a1e1dac8f981a11326474c81e868722814d0e8848a9c8e67208c399534190824cf63ba8ae4a6771c045c2507d86560a52399d07d24b622043998dad219f34148678a9324162bd2867cd052092433c905c335080a0e348d6c81f246a210a867ca8b1b6a343a824c9b515362b0451989f715fa1c042198335071a0db40fd881f047a086c6fc8c5120911cce3998881034236b44c986830d0e2b8c86783bf22e5433e867841d201a474a867cac11cea1ab43808497236a0cac5f091ad051d264e6e08992a0fb2b8c0d0925b07723ae444088230bba264c8674c938bba0ee45d485eb20fa0e0c124862f088e2f840bb920a8bbb0ee475c85dd2421264e64992951325433e5758ab7219e2b922eec3b91d721772884d109150d4cde1048290a64b178c2f29325098e4cda8b9c9a113c6287c5758a91149229ec21991729dd32a945248a7b07e23ba299ccae7156e3254572533798ca3d563178f550c51442619a9108a637179473c8b9f26354cd657e8a8516063b9453645dd8d061a1c2ee8bdf17514cce5778a7f1952299a908c6830d0e484275cc4451d714cc63b68d22a65f0e341ca8a56a65329bc7728afea1d743ac54053258bc617942418c650c5d4c8e2228447200d4c7e2f180b30c494c6e2f28e79252a048a7dbc2e308452da61718b68980304646004e5b9cb604641dd8de90d0646a47db531590aa43cc2928c9ca11700fc02083849b0b361416a41a19046068205bcb0b23fe02da7ffc7091ffd02de57a8a6d016e2a6a58cc2eb002a473c58c4b698f3e422c5b44cf597be3cbc67a8f0c8937126c3b453139e6a0ada986c32314dd4bfe217831b08d94a6625a9298842b22a4458804b042a09ca977c16f07d9068641081a0a5c70c6c3fe41a1834229ea96ac44d16310bae17581771f912c660ba920f013e1a2c58c92c58a5a33b2175c7e305620bac2968768a56b1a24814852b0fc22cd43178fa121160f8c3b241a183422baa954c513097506860d08b3115cd43de7d0908a92af358c79a8ea301a51cc64328861084a1e846d145ff805a0d520d0cac7104236b443d92a9034215d42bf8aed0af6196c414921b25b6255c81e816f0ed618b43188b2f15ea43dc6878ac10bfe1cc4282848718f54aa641081a11052486c6498aeb25034aa46d64c938a564cdc4ab41a190f62084414921b256a1a4c6498d63039a07440e98d7f07da3cd4316842300f206840699280a56b20846d6882924364a5420e8dc125572bac954cb7315c94a8e19a8a909b83474c3c98cab220e35fc6e0419d83ce06746e051eb95ee29bc8f58ca90ed6474a94ac09f02ea18a4317854b1afe3e8432c83eb03463f6c940d2810a62007415b52818a5a0acc04c5247a52a2a6a90dcae9209a36b2903c8c901cd47e667e8c510a2d41360748af30d5a41328abc3b722ad41368fc80e9a40e486c07486750cb61ab482640e9a40e486c33a865b01d2) (ReplayFast.packedGroup 6 0x18943148175044e120c02146a3a4920b043e48cab13e205bc5d344db91023e8403587250dea1bbc3ea8df7056e05d441191b885c7133c592425580d609541718821249243dc76384db0142134c6b985e30bd61a8c2fb8123106231b226dc06b04aa20849248ec705c643dc26d86a310464a546bf8ef3244d1a8e7d09307229e12142a586591f722cf226dd2491b8201d4260c017002a26fa171cb610c4a18a417184d30a0615f49148c6f137d0b8e5b08629104620840b7817505c6489c85a83e50d2e4c2c8a785e310621222171c62902de05d43128b6120ce14944df90e3054f1a5c985425584aa028c050806b054e1cac2648c090aee0b8c4109249098200745bb8c11219113067638b2685c7095403582a70e5603c431242a784aa01ac41082a70c620b8c26d42a79046208415342e39ae6128487b42a780d609541718aeb0f32140c24f8b61013a130488c85790ab2189c0b7807d054e0f941f79340898333a457591df00d613042ee8655965e394230fce1b157517765d88a908a07028c05090a30c49130612b8c6f08ae0e042be850285c72d843ee90671b46027212ac06b1042208c924929504aa1cac17190f71afe0b041f2922709120ab476442e380d60954395923902de2084411929524920b8c9138489216a131402183e50d2e408212ac821098218c487b825509b7477c41f8aea898320846d682e323be2cbc57542c1a492370403a8017002a010c1604255a49201ac6e08075002e0952244c6f50dde0c3c3f7437d8e5a093c37a42e3a49201ac6e0906704aa1cac16080431b461f7c00a42c1a28e13fa12ac4d509fe1f7c20e42478de2095410292a121b108b653d8ee514c5089e37a8df70ddd03c62be85790ddd03a637885810de901ae035887d01e102de51e923280d703c44148dad00d603a4338822c80d703c4443806b01e217bc33882c11cf217941718f2f044e41d426188231b5a208405b8425230623941818247264a35ec39b83bf1c19091e4fe91ed24b227b403b8fb716ad02de72d86710bca0b8c7979249162626fc32a8d05055a48ec123920b016d0b8e0ba81cf2471089e4118821233e177409091a9255e089c8b983e4858301ac078867120ea12942f7882310424c7c059864305c6221c3178175215e0b0458942e381e2221c078806b0ce241d4059862f02ea17bc98f91dd091218c42f2882310420b8c9918b7106fa483416c92ad23be20fc65942e3904219c483a80b30bde4c7c8ee84890c62129441183e516260fbc8ef88451f3901ae078888700d5068617181a0845f3b2c55c41a19e5e2ea2035c8231b5a2084078806b0342196c3398677200e08bc26d82e31cb61aa42608ff489b73abc67342e387723ae2117c677104219cc803882309b60ac41178f1d232e2394171422f87ca0fb40b7861f0c463edc11741a1904236b435181a109822c145988b0a8983484472d41a18d46195403588211b5a03c40d0879f084a111499184c116e61d4c6734b7381e2208499185950bf21cdc5b9817707c637b497a85790492189495691dc96e718a43178c110af214123cfc0f110420684351865500d648e4924879f16e537b62ca85f9246e107c415850496e736b4410882316e632ca673d32916092dce8ef8b73266532ce8ef91088f3f0ee494f9179144a130497a46a39046208407886a313fa2c4c659919706220b8e3cf82e313da2d5e80783e0962727f491c924902de438c8248fb70d2e498497a49fd80f6190c883496d809e0efc8e146a381e220844b686a326464b1c31891dd19ce4962351c0f1104206840358823247205bc6a186a313fa4b1c295864323ba438c7db921c93fb401c1588ea507ca37dc8ca496d81e220840d0806b0bf2208c4b693230b2a4b1c29586310c8647744f6925916e21dac88487370a1a013c5ab496d904203c40d0806b104648e46a186a322121dac92b8389201a0e02351c3b9253e0e0c96386a31f8630ea035c82101e201ac32d86730cee2c4c8038de51d5e136e2228ea5056237dc5fa838907020eec4fe406b904238e46d6806b09b3477c597406b81e22084411908b00d6136426d903d20cd01ae922806b1e3a32cc8cb84a305621e7c17082e313ba479481d896c80d749248e38ded00d634c46d1903d1bee462a922d2451e3a32cc8cb84a305621e7c17082e313ba40ec9595245a492471c6f6806b0566368c8ee903d1bee4ab2845c0f11042208c0d0806b0c8e4774155903d2646422c9248fb70d2e4124922503da3ba0aac3238643207a14ac8458fb70ecd48ee93483e507da0b7498c50af9cb63e7490890af15ed484621987529f3b2c2c8ff8ac11f3a2bd24bfc97f14a547ce7db83e49e3b190c292930511ca3c7422d422f993a08bc97e4fab8d6a1d42744cb0b160629b405a8afc9967116c33b81751f563a246595197a3aa496422d91dd0cee441a6bdd1970ea635ea8cbcaf515362a14536932f232d42fe58590bf153547ae3848c7ca2132bd45428ca914d93fd68848b0a8d5317e439b804f077e3cec3548ff4a17f10cc85f44c18b2a13048519236a3b329f493e8aeea38f19dc6e05195a492028c824809b231747648b9c227227f4bbc34b50e9886636d286ac32f05a60b741f250cf813e028c1858df707da0f9491d8290a17f2b4492e8a84a16b2d8415682a3249e026a855caa71562)) (q (ReplayFast.packedGroup 6 0x3c1b384490dce1a5c00d8177034a0f9c3448cf510ea445c17583b506011b9e224845704ae44545e388370de11a5e0e2800f06ce01ac34b88530d1233d441b91168d2f003c1b381c500d61a5c3448cf50fce41b2007c82b001d1aa600e801509aa1f9c6d5400f838a1aa4344806b048e003c009844b0559091e00a91cf0fce091a007c1c510ea17e40e286a90d0a25b4093868900d61cdc3f3844b05d6026c37784830de20a9c411824f00aa20e4373800e907346e431646e782de350c3738f451071003e8ef800f165e36b239bc0170e6d25b60e286a90d1201ac4ab886b21b1255e3f3809b098a1bba354c5f9038a01ac41881a510561aa2429c5f9034a01ac0e28831083a0714035809d05c621d476341a580d60714418801902ee2d84009862f0a56147443a81a49063112c49a46a990461a5c00a806b038a1f9437784d3024e03a41258c0910ea2cf407886a88dcf05bc6a181e702991aa68ef8055105a20bc31291c30c6220fc0074697838a01ac39b861f108a24d400b461f8fca133c37745f990fa07122acc2590de50c065b98d7f24ed0b865a98d7e84ab027c1474203982a00520e2c1c500d6080c39288810456095400e8c15002a19dc0ba81d31ac6483c4118d7f16e631a212ac06b038a080c392822b1102208c12a87c91bfa0a8c8c4816f05c219dc18087370a5a3a2c6bf8d6289b310cc54d42e1908a0b8486c425580d607141018255013e05d40e9828e84ab1c94115884504aa1cdc00982ad854e2fd212ac7250456006c4438558845715fc2c186ee8407208412a81c500d6208c11582030e5a0ab40ba81d3241e17e2156c06b038a0954411822b04061cb46d6801510621362101c203013e05d40e9920f0fde091a101c845002a4c2c1568831227e080a115c06b104609540e2822b0df61cb4354861f10621a5c0ba8301013214b474590f70ec204bc37389dc8d2f004c00b86968c47188c1f646a980d608ac39686fb04aa071430f86a9106301d43ef82b10ed2188c5b483e08d5319dc1b080130d2f30d473a8e65003e1e846678c7c8c3f01ac115872d104617e626c8a81150e29fc05a8a5689b31364744422b8456223a2acc693229e089a180c1d103a6255a147d31307d908ae0358255038a19dc1138845051e08ac170c7df05621da45fa852d00850a3e33b836100261cda115c06b04aa071433b8845044e208c91382a717ea010c23f848305c20a3c115879923be0714744883f23ea18c41f7862d05ca05bc03e869b0ab10b8618283010de10b065828aff192a2b0a153c30706161bc2147c1c500d619dc12a9227108a089c411824f1d860c2c5fa8043098a0c2c4c9828e84ab208403581c50b0615fc377872d23de028c0508255167a095c22d82a684ab01ac41181c50afe160c377857b0ce6028c050883104aa35cc4f690f70aaa48b4171920284ab1a0c33980a301421e6409782e317e648b47d08d7f056e40ea0e2c255110e0712111c22323090a9e69d83ef23be210474441c5905601ac12a81c505820a9c44180e901e2092c312863105c1128e2699074858301ac0e2882304aa0a9c44182c10f3204bc171930700d61cb412a888316c218c425142e1a3be20fc74442c184aa220c03581c510460a9c05080e901e2189431786310c8605dc04e82c1099e1214377857705c2128e917933485c318c4128812704a236b425185f90a1a25b41708405217d0b86128804f108642fa153c52b0fba35da0e2c255110e0712151c2ab0f261d8a101c20104061bc43cf83e4838b0a8c12a81c500d620ac15342dfa06e187a153c01d1eaa05d400a82ad1046220c42283e5003a2dcc29886250c5e191c0ba82a68583453c83a42a39056071412a888300d61224518914f00861aa424184c50c624774676809f108a0b7c12a888323ba0a8c323863107ca01ac37887a110460fbc34b8dad051e0b041c4838107763522147c305219e0a3c1df805285bf0a8c4118301049e1e6411582e507de210c74442c185824b3487a8c2115763b9452e41c590560712160ccb310c62a1a0e2c1c505660954441806b23da01dc6d682c1084a21140ba83eb07de2d3c16f87a1040e092c65942c19b820b04170930a838b20ac12a888300d627f48f6882300ee214c04f8d8b238e02647ed81cf01e607142fb8bd690a7211492487370a5a005c3ef89ec838b01ac12a888313fa208c8f6807716260aac04f8d8b238e02647ed8425039e071442980f307de2d3c6d687a117521bd426a8d391967218c5828de314dd2ea66d6823110c638b454e4b5798e22b42589cb13108a0b047db90e29627111c8e34a3182ee28c45b0425580d6496c392825516ae305458980a121de03a25d3c6ed102d2dce03c8d7c96af01ac92d872516261f4c07886ef0c5e133c0ca4b13a4b6220412a806b0e4a2c4c42241a59f42196415b81a520752cf629587dd16f52c9e2be857918dd28c65188cc69627208c94a4845844e2f845b886f08f3f0c443f744db8f4a33f212ac06b04aa1c943cf8bff09b51e7e12a8881249201ac392879f0142028c3e980e918121bbc267809d0496081469d83ed02de1c9486a8d1910463eda3cfc06b0e4a136e26d8c15002a1a8e0ba923889b72204924806b0e4a1a8c39b86a909b6120c676862f0faa05bc37886590602155c2a888168e6f010402186f48d53) (ReplayFast.packedGroup 6 0x2b926c7c3811bf60e225a3c68916722c3c5718bc1195e1e8c5a38ed70462173490d812f154a2fd43b68b67089e0e2428882b496732ba417586890c122c3c59c4d01825e21ca59cc5cd2672137c59c4ce79bee333e1c4838107662e7c09246e9a53234021e8cecb0dd22d4a15fc3f308ce0afc1e84c9d841618145a483f308cd30561f98b48962b006c34586f88d1316a42e6812f126a113c184830d084a1f9c43b883115d22a445528ae7067a0e641b780f5020e1a2425285d5162a40f45728763169f4314428929a962b04bc4188935061a1a2450f89e306121f9c36b82e7013e028c42e88450df61a2c26a903d1d7e2b94531876306461dac9098a010ff91a2e2418e708d131f9c37c412f8d161a24097841c911339bc5d18e648def1ebc14046238e5e1422097c12f0c461bdc03587e304b2402237bc6f7025e0bac311887b154a2b9c03586851111258e01b8cfa91132a4458a8a628def04bc311806b0d0a21d41758aaf153629b4213839510f601ac43a8b030d0a0bac4118b4e8d0b1cb442946238d0a2b1c32d8685025e0bac37b921b1112188c5528c8301ea3ee42278aeb1f1a1dac7798fef0711255e44e89628c472b1c5528ae30c4600ec25b84b51782287c6808a90911321dc37b8957025e2224412865b05d61a1490d8623158e113c1758c8301ea00ec1b38a1f05ce2b8c53d9177096e0e8c1f88ee906ae30748ab8e5f258206b467d4957825e0bac552488992ae1a14563865b0d0a0b9c09782eb2436287c4448bc117eb00ec5718a91096e12d46804b71904a29da444d1bb13222a9c5508a890baa175c08281071bae1ae419f8f7e8def1bdc0978889094a255e342865b0c4522263f186890d0a37f46d28b6a8def224c3428ac7025e1f8c32d8ea1094a0b14183884b0ec51aa652d92171ebd0f161cc8dc285132bd41e28a9a848f32e4555412f848e21ec3428ac7025e1a14354865b0512188c5718c83143e2b9425a8bc1007616a435a881f01862a9457588891f1a0d0c049863d235d1aa6574824710ee04bc304844b1a0a2bac5718ae5143e121637f885885ff1bfc38b8ab8851321dc123412f8d0a091c32d828910ee04bc7e08c1512ae0bfc3ec84848c473a845634485890a12946d244859d422b2c5508d8f15a10bfe3ec844b02ee2fd41f382ff0826167440b86f70a9a3272097c24710ee1a1432d812f158e12746418e8b01ea2dc462d412f8d0a2b1c3428689048e112c43b868b0d521f640978ccf090904be3428689048e112c43b868b0d521f64404812f090b16a432d8c831d4203d4252848502ee034c1f380d507de171c24b9122890b026c37c8485060e188a4f4d1bb0baa2a82144c289048f1a14123800f20ea1a14123806b1dde003c41189e921161bec67387e71d29422e673871514b53bbe123800f0d0a3bbc83ad1bf1556208c57c86af1baa2a02777c247001e01ac777882313d32aa43f38a7f13d2412453349e9873e27a443a8afc9ddf091c0358685001e208c7775057859a2472777c7e71dde1cac82b8ce71d2b41b47b99075084e0ab453b8e9514bd41d653889e514b1415e53986af0eda339c78486ce9ddf339c43a8c9514ea2a7c52e8eef158141261278ec299cf1cb467343c597220f145a34247a326091a81ecaa50d5e207c19e8b711521091e5748685048e182499c84df161e2ce65738ae51a0a2b1c4fcc5a9189212446288ae313f22e448fc89bd1672163a810c4271c590ab62d489ba848f091c99c8685055a40468df8af915022aac7fbc6af1ba90ab632d87e70559091e1238ae69a831cbc7fb42ad958e08b42d4872f049e35042ea424788964ce434586892022091c1568956a0234ce4397822ca01f1244018422d845a2b92806cc2d1579401e04f80a3108a45c27fcc13b13fd3fd68e48aea9fb7094486d4ee59dca18ba7e1c44d10e5259665989649f831c9c0cf4965950625945794fb9889e4ae27dbc32b23c13e7638c8a689ef7399c5364f4597e22bd2790c0a10a5639c278ed1fb212d3bce227915a9dcb15e42418f548dd3112c3744ecba16a3fe2764cb0315020fec5554ebf8e5e3c82745c6af15f93a263888a809c732c0c57a87a31379383653f8a811a9e2a126f6d2d524092fbe5608bef15a1378e83386250c5214940b48cab24f535f65788aa71afa2a4a5fdc3b307050a5e6db8bfa844b0cb41128296995b1bfc6564dab907a119a6bfccc7150935f64d28a231d222bd25b4c6850146134c5f9913d16d12dae3ed8b6b0a5a1354162830710121d8a6bdc7d1112535de4398bf3108935263888b029a732c0c63e8a6c9a3331545544ce999d247d45ba8d1099d32c0c67e8afc99cf1f9c7904cc799222aba171c2e3002d27c6851851113e21aa412587e51f8127c68ce897313e21e846634ccfa412089a663cb751ce932ce57d8775160d31a638b871914b9216e15a85311eaa01e442d4c2189061bba5f9c7e520ad2ea67c6929c96e3113c9444b699ce2428c5938f7a969f29b45578ebf15092c4e61d838894af004c00b803c93fb1c548084993a5f22a9a4b6c22b01e218ba429c7df1e4120e63ee84f6906f09441dc87379c763492373c0f10906089a34bc72d04a20ee476186f516e234922fcc52d1ce10ed63ef8768801f071400783018d16113435141a582ea113412a400f838a21ec0e2806b0bf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8b6250822d025e13744048893146b14ac3f08f210c5e05b46b34809825e0f44116880909ba35dc31348098c12217425088091469316e3d78c5a946b2b1c5718a910dfe28d2404c4dd094208b41e8812f22e21f6c2128d93112620243788231154a0f161e28a90998f2bac5488993867a251a404c7db0e4e1ca440484d50ec60b142d3c20504b5137611684dd0fc204bc2958e9a89bb2b1c6638d7b10da08b4097887707a2331c6808b0f094235ec0b989931b0e13746c587a110ee3e9c140823122aa0e2404c81150c062a9415a85a70ebe107c10385050412227c6e0c82514e9362e1e89286932704bc1e88d01189a362c4128aa7132629f4512915f076e292a6c5c84d203d361e42690669af704bc1e888731aef114420e4d01a2e21f6c2288c34998f08b443b8cc70fb62c3c250885d0c1228d45484cdba0ce27743188cda946b28d45714cc79a020f4425084531973213484d4b5f904a29c251acaa51d7e28d419e8399047e0db259ec33d06de04144508bf511be058415f49d986ce11248148dc119e91286250822d167a27644494b3d967a11341e8841c967b1284097822d0c4f3fcc43944a1845a0f440978627166a1284895844d16792cd63f08b34967b40a44398fa92255189e1b384492052357c7fd8cf516a614940ba8626894308b459e87e107a21284226841c894304bc1e884a108392cf60978fc3045a0f4459e8b350b520f4478686ad103e0cd44128e6e967b3f0c24d8c4d166b14ac59a8c9f10a20aac3b244a19b1605d4907809909422d8224dd1710fb6113461a852b167a2d7c24d4caf830a2d22605cafd16061c148e04b6b96d62bd25fac8b51162227460581051e1517e6745881e845b08b457443cd9af621ca14dc45117f508b614d849d045a2baa14dc29b06ce08b41e8812f202a112444987d70bf10a6e563829b045a2b8c52b86ff079906960d28175003a3d5214dc22d17ea2b1c14d822d195e0f443e8812f10e6113437d90d919722b943e883d1025e21cc22686fb21b21bec0978cf10e3218c45318b6101d2467265cc6fb025e1f44439842515362d346c3871714a62b0402784c90b2e3b1c2844caf845a295c1e6cae51782287c5758a9101261dd467890370d5e31446c18b2f0c3a406c80743439e561fea14dc893045b08b4574400b903e0d141a18eab068a0d0c44c800b11ea24dc620829b079a37ac120422d845a21dc573422d845a2b1a48fc91f11e11dce19087730ff927e676b8bc10ffa1fec7cd8604845b1fcc1168b0f0c1227e262dc23f0501303622891cd22b248025fdc11517f52c560848512845b08b44128b1490e33e645e0820b0d5e25ec6248c511efe311c4384b1595ca2c5453d4c0b917a22540828512962b2b1c55285a91fed295e01d8037206a276a311ca75092e463a2fcc6a319e908b62fc844d10ee0f4452b822d0fca004c311422d90ee2b9c41285f9089a295c58a822c96fb1de462386ce969f0a743aa4b1587a21cbc6044a5790ee4ce2074c24b01d1140e281809d04961be42bc8b228a07140c92082e2905b1a2c7ce8b008d171c543888a6a8bf317e409788730fca28c443b83d10d46188e3f287a1240a2df400b801514ae25cc00f876d1892348c38887fb090e39942c386228bf304bc43987e510ee04bc1e8841d02ea18a431885f88d131a24580871715791a263888713157d17e659492648b47125c55f44fd905a17921e8c3d100d604bc007809f0fce24d4227882b1aed124e00d8c5a87a32ba409783d1169e1a2c3f18c0d0d122b1c6978b1515c605cc181809f01462a942498f8d0ed649b491888170bf2168c60580d109eb322431444938fc634bc58a81731b260c0c18684251d3a028c54d8e83067a1ab437f839906de03d45ce85e509ae13f427a82910926443a58ad007101247523ecc999142e2b445508a8d1d222b32345c3d1169e04bc3448ac7181a1f6474e8d2f084a2c5434547b7867a0fdc714468b825e028c5528d0515c6027c24e8a33136a2bf454d833d07321bfc40f8ee106de03d45ce85e5094a1a2c26b85f50dba294c3db80fb16412c56097868907a22d3c5638c0d0fb234bc18684251d3a028c04f8b1510b63d545ce8157094a132c65786fb108932be552849d156e27dc54d8cc71d16125c19e8399057e31cc40f84ed1dc207bc1318f66981b224c5a7c12f07a221dc60687e3169e027c051884b90964a325a7c5f90fc621cc1848b4f23a917e604f85f9013530365738ae507a232e46fd8b0f18191a2e00d868a981b04bc04f8ae30f4632bc252834718193afe5528e95884e2a42514ccaf06de12945144dfb99720f4404f80a3025e24d43f3830d162a216c5ce84cb2671339e64a8a9e99731a2456343d1825e112c65c8893025e213c1e84c5b8986430a5b5cafd0d6a316a344cb6b025e339c34487d91d3a2b8c2d48aa51522365e356907a99cf04bc2258cb90d131a244494cb98fb221ca1b5c5d906d61b825b5c6890b9a04bc49a88931062113c5fa8935061a028c80388f716d52fd624e8b479d16316a344c8770d1127e66828ae5192a27e259ccaf915e21ad404f80a31972365c74e844f19cd1a2634485cd1672486c173812f10ba18245878b470fc63a7451ac5a91d9a2f045718a1f154a2fd435685d5206a2e4451a4b478b9a1a2459c8b47155620946cb4b47968e) (q (ReplayFast.packedGroup 6 0x20c49248d2f0f4204fc252824715f22bbc3828d050db9091e006887f10f219d4418809f0196112c924813f094a34bc3d0824715e21ad458786dc848f003443f88790cea20c404f80cb0896492409f84a5045a2bf457a917b160504fe0068675173a36cc2f140cb801a21e443f813f048e032c13f8283209a2a0a141c28305c20a244d489eb144e2aa45658d1115de29fc2d48c1f066e0e8c6ea88410a8a18fc1ab8e590d6e1ae45a242e1801a19d459c8aaa85131dbc5d4428395a22bf45578af5243e2a1213fc00d0cea3a74187844f013e028c66740cb801a19d41238e9d061e0c2c3d0844f027e21e443f809f24923c945e3838907da363c1f7838b01ea055c0b7917908460af40658afb15e62c1c5808a6b0ede47aa065c27f01962b345648a5f0e0a42ea065c2e70b52176401d8bc11c1a476464180cb096a0a0c5138af91cfa299c38281b11d62375a141c22d1bbe210c0378a2b06723d5a13fca3315a226d457e8af516062a1453686b50e0a1b7406584b7096a302c64192851bd5091e006887910fe091c57d8b0716021dbc143824715f6003443f8b0110f208b45834247827e003443c887f04fe1f645b58d7d048e2a249298f8c848f16a45e08247144e2be47488aa8848f1ad412387070ede1c143d187fb17223caa13fc00d10f221fc13f8acd159608b4568427f84fe1e8400688790cea04fc43f8609089634145878a5705062a6c505885915290a0e1418ca321710a0e5e08d050b5228cc57e8af5160638e47a28c9525322e441cc8c510512163c49c893d1bce3cb213fc44b001a19d443942778b523dfc35b86b917ea02344ea422d801a19d46648d4f0c620fbc765413f801a21e443f867510621f9c49a8e9d084a477c09f9019155904fe3ec91df0b5204fc54d8f8d151104fe09f834923be05e41168341067a0cfc4c889d3141e2aa45558fdf073202c465a8e5923d218f48079136845b21041fb89bb155105e6557833d0bf104fe8ef8f730bf221041fb8ec9166229ca097d19914e50036006812f00d605e43ed917110f604fc00783d104ee3d1c76a822d0c52179413f88350de108b6006800f07a204bc035817922e21f6c09f887b04ee3d1c116872b0de218a413fcfa121ee31fc3b142779a0214ac6b98c3d107108b6006812f00d605e43ed800f22e2364c11684d520c108b60078bf300d5088e6a1814e834b120c26a419f8e5a20da0bcc13f001a003c30041738a2233a209fc875001b2ba4006812f045a06946358d2f027e09fc4498a35028a05cc21280a107a23b1c0cf8b9d20d6452c08c83790ae217fc2848a3100a2055c06789ab02f23d0440b828306ca079e24e8d7e833f31ac6978893146a051405084c70af217fc73886250c5e0ad400c8fa10842033c0b6882703ce2e2c1d98365029609dc80141458142134c5b4851d20d504fe097822d034a0f14006c27f034a04bc00690150fae224a006c27f034a08b400687e10a562eec81492b516f605bc0bb83e3013a32ac5a1400d845a04bc00685e3173a09fc76381a501420f444138b2505c2006409190c3028a04fc0cf851d0c4a15442c287d72671067e20983651b0a088a006c00d1a0a09fc0d2822d07a204bc25285810af213342b98d2f11261894317819f1f4205bc1f182e10cb2155c40b832f104e088410382311a262b8a006c22d04fe04bc76381a501420f4478984d30fca0b8c5ce85e311260b8400c91450402048c3778827028a04fc4e2836507be0032170c3d1025e02745b08fa1056e4154170903a878b31ac7598d2e84ff0694097827f166e40a459a8b5310aa21442128825079a2a9213fc12f10ee0f14591851115ce2b9413f8ae2878b06941168f1309a61f945ce9161045a04bc0d284d3173a02841e88bf3078a048c4268b60878b134c2f18b9d0fca21dc05081130bea140c39f86ee834b08b41e8812f0982069426e83c508a2189a2ffc60720590f161e281a5025e0f4411684c109ba189c0e78b9d094a2b8c2ff87a10f962c3c5f845ff89ba08b409783d10982069496a8aa5025e069426e8627084a331a1e2c1a5025e0f4411684c109ba4b548b887db1a0210940e781cb1126392c5ce862f0c52129429286310cb205f40d19077229e07b42ff8ab70e2e0f144c889d3141e2abc24b8f43092a39aa2ffc24b1fe10f165de83c514da125c75a8e2689bb08b409783d1098232e41168d2f0f4204bc2ff887707a2130458784dd02422e74252838904621b8c57144dd834a04bc11683d109ba130464f8bad01ea045c41291051ee62a9462b8a90993f17fc43b8b0f045a34bc3d084a5193d35de08b8f92993f2fc457145ff825e0f4411681a5098232e48b843cd9cf629ea0d2c22d025e0f442608623034a17fc1e68bad039228c631486311fe90f36097822d07a213043118d2f079a1e842528ae31a0a1bfc36e480986ce36fa1e6c22d025e0f4426086230bfe0f32311c1cf03963b945ce45ff825e0f4411684c11a5e21dc3f685ff229a44d45ce84571b8a453a2ffc3d1045a34bc09788770fda06942ff885b1eaa2e740ab84cb104a2a943118e95192117fe1e8822d1a5e04bc43b87ed098213445d681c9109a18a2260c0130981137664f87970556105c81d8b4309ba34c44df41a5845a0f440978a31034a130226ec44d239e005c4df422d845a2ba2250c5ff0b85) (ReplayFast.packedGroup 6 0x9de212836c82e704fc30f800d0cea1f944398eb300160de44cf414580162a64567814506820cfc005800d10fe2c0457d8879160e28bc4f989b11a9e0a240498407116a227437d876f0922360a0a2c00b055a2bea09fc00b15f6003443c8b0710fe2c043b782870016032c1809204805f1c141cc828904ed002e005883b0196003443f802f028a04fc6888326827f003443f8af9048e19d40bb8175098205e40a08aef027e131c6758aba828b00bc00580cb07a2003443f814506861dbc7c6822d154d0516123800d10fe20ec33a81450982188c0e48d2f17ae1e8434e817325c90f46017800d0cea032c1238175098205dc0a0813f0af24b94318800b10fe0f420a0c00d0cea05020bcc4d31e26112409f402f801a21fc005802f02f234448fa43e3802e004c00a897282f300bc006887f001605e45508acd07ee353a0bcc00b005e05e4006887f06872aac1fb91f4864f477c42041798196002c01781790ab61dbc42083f71322283c193429ba16229cc520829b151105e63b788411cb210241fb899113a6283c85891bb03520a2445881790f4e1c44103c4151a2e1fea0bcc76f0c0a22f43d491290ffe1c74795402f801a21fc005867502f2081c0178af915de1c141a1838b1f622f1c80a8231079b1e8414043439596003443f8af90e0a289c4f589a90ab620ec33a8e59051209dc54a90150f42477c1a1436b991e0f34783434381261c141a189f9191e06ec78342898f0a3eca13bc0930b5222d413b8de7103612d41b5402f8016081c006887f005e2b241168acc805f081c006887f05122bc435a8a2b001618240178a97089212121e6c1bb0cd900be006887f15e21ad40058f7f066a406c04983d10c7a26b44f78a2b15e220ec8ef8b0f21ae2e0c248802f0c390a2600581790ab6081c1e6838b07320a242248bc71076003433a92491992353c31883ef1a764672144c76f152626343828288879b002c3b781790ab6081c3048e5910820fbc2048bc1199218f41e687a110da0f9414c847a879b003433a8cf902f2002c2ad8bc107990a263d184eb0685081e0bc87e5001a19d480a887f0016032c10389a913d6289c57c8a9515963ec41f187e5001a19d443984251f3216a42ad80a1245a46740f6827f01fe041414487850c7a12342e289831bb50a268478b4911c60a22103c00d02f2156c43f800b040e266450b83271599081e005800d10fe081c1f1c63107a320ec9174207801a19d40bc87e5202a002c41d83d11622286406580a1245a46743f2800d0cea21cc074824b04421cbc10389f107c618aa1e8c0cb02f20284916919d03da002c2d487e5001a19d44398425202a21fc5e08a5707a22a5c13f80b101fe0414515883b23be47d441f8b2f080e18f445a88cd113a0f7e07384910b8d0f460058bc10fca003433a8873084a156c1e6c20b064f497c664876f0d5e1c444bd8c951b061874187cf2b19890a26105827f020e03fc302828383ba11b213fc5d91d1e0dca0bcc00d10fe002c06586750c1205e43f68fc3079244ac0098017002a33d4626801f124600cc4b986b50e0a1e8c36e8e5904fd05e6065800b0602003443f8013002e00544b9801f0ede21041f78c350f4221b419383e48017032c006887f10f22bf4581817915ea1e8c144800a828340542be85811c0a4b92005cb0315fa2bd43d187050d6a27dc4da8a330c122b442d486dd096e12d436f8141155e1ba4005414196062bf457a87a30d6a1c1436f82310ee62b4436e84b50b52479c4fb89b51466003433a8609079209fc54d8449202a2f1c92487ed1b6e0e242bb8d8f024a2a141db85fb028229b469c86ab1d621dc45a0427f8d6a1b7c25a84b70b52207c6f38901126626120bcc00d10fe21e45818afd0cea09fc141800d10f22abc43f8b0315a205e418787a110da0f3419b8a85226229b438f91df18f90f3656885a90bf10c3e006867515a205e45578b0315fa27dc43984251d16352443883ab14da0c3c5f441798b5205e454d427f801a21e406583cd04fe091c0ba81771cea134c09f43cd801a21e433a8449202a1f941e6427f801a21e4065827f10da1f9473a8175001a19d491c43cd8d4639d2170c323046e1d24236427f8196003443c867510e6113443f8b0315fa0b84604827e86f305dc4b642e1801a21e433a887315a22a6c1cc84251f3216a41e4887f16062bf44da8a330df60b842fc881b061e29b46f58c4318a2415a187c72f23be30b456042e18b520aee19a85f8845b1dbc00686751992418c5b340cb801a21fc43c80cb15f62c1c580876f050e003443c80cb160e21fc580822d15f5091e00686750c523b9415d40cb8196003443c887f013e19d4123844f1d3a1e841878dc505c205cc73842e1801a21fc43c80cb048e19d422789351d3a1e841858f2507de47d4144c00d0cea2bf45818af50d6a1c1436e84a50bc617b413f42478196003443c887f048e0a2417082e306f226a45138aa9152a3ec486342e3955646f417143798ede35f435a800d19a24b9c288863125c90b86144809f0146003433a8b2b126a13cc212885b17ae17c4882898105c60b845138aa9218e2a52171c00d0cea2aac3db8a9685c3353c1fb8ce685132bf45578a9b16060cf4213839905122bd43828a2885132bf4006867505072cac13fcc951581091e065800d10f221fc04f86750896))) (q (q (ReplayFast.packedGroup 6 0xfd460a45578b5614722a8cdfd0f9242743b04531a1ba3cba28ecb290b85142e71a800b0471140e7e58a9a89ef18d455144f587d60f940e588e489e738cc3ab928e89bb346455744b79b6a2a6a24fcdc324960dca24dcd9d1615123656f877515b112167fe85c708f7125c560444388662a3a213cf8d1561077e33e85ef0bc903be08a81df01de052a210cf351d460f9a1efcaab13922a9a1e8ca7b152210cc1e1412d8f0204b21e2c82116150de623984b886d72e0c3fe8a05058e098489b43699e222baa1a1cdf1070a0e0c33e867917c10cce33c91128653207c78c835d0676225420188b0864f1af440f4301990a0e0a175c0f10a610b960e8828685c7231c49685a91906175467d800709750afe71a85c685370a045c187a11fcd0a1e348800b0d2509fe34685e2848f002c01542398b5616a45624127803a08846018015024e131c285414382862b4a093c03f024e06561108249052505fe69282511c75035e1d3833b01ad04fe05f818b167d03462f281170981023e4108dad16162bb4443802f96622c12006c1af035a0dba005c00d10fa002c017813f011e2ab4006887901a22c1a09fc02f001a21e409f8aad160e21fc1fb8d2b160105e61cb8a50827f00bc00582eb1bd9034609f8f8c805f002c068802e827f1dac6b240d1801a21e433a8e170fc221fc27b408f8a561f84006867516f647b43179349032900be006887910fe002c33a802f01a204fc0a08179011e2b345558b03145627bc5788c0d07ee21cc3d0820104723a1440d8b0f0dbe263c0bf423987460eb45408bfb149d080600b907e811f002c017808f02f3003433a8141027e05e409084c0811f003433a800b005e21e40688609011e225c100422d9e5e2f7c44442018c12003433a887901a2023c0a0813f15ea2b4473a86ad001a459c3d0845110f216a438289f7146619d436f86dd02fe08c42528429063608e48aa8cdb226629b44db8a85076228920bfc00d22ce1e8422881a90b5221743048b910dbe248411887431905023e0a0813f06ce26444e98a0f155e2a848dd8aa721621c1404781a922ce1e8465b82011f3205fc40d8289172201845a486051276461a100c3a3075a0a6a0bfc705253232dc7cc90b10352283c4e9899110ba0a2440f88b10d72252444a832901f202ec645829a82831f8c74e408f941e264442e842510e61e843f190b103521c1465b8289012622c45a48913129224ec221808f06360dac8c3413fa2e2113c68040d1801a19d417589d8805f003443c887f001604fc0a0802f05c62c0a017c00d10fe21e409f86750c1200bc0bc82b50a5a05fc54d8a8904023cbc3f18bbd1f1a18c43b58629251a03444e04201801a19d40e484f482ff1824006887f10f204fc017817901ea0e64510800d10fe21e409f8609005e05e407a817f073226445078aa70e0a080419a833f0512024c1168373211e08ec89b8bcc845b206c212836918c234ba100c399001a19d415a852d01ea0dbc1b88425046208ec6978a5b0fc61d7c8589033023a4ab44df417f873228845574179801a19d45eb8b9d0bda1a7483384d6805f1d0442e817f02f2080419e802e84030e6401783f7084e3aec6858c5701620f4c1ea81f70182240a017c99113a6283c550802f154d05fe54d8af515a228cc4da89f7155e1c142d4842707320cf47cc8ee106de08fc11e8107020a375c7508921037e105494c8b3d02e7150c2a28c7a8283002c006887f10f204fc33a91710fb610940a08aab1606264c54b41418016003443f8879027e05040b98179001a21fc43c813f02e6003433a8b2b10fe05fc40d833d153e3e7c616417f82e6003433a9171084a1f6c4a3800d0cea2cac0b9839922e210944c889d3141e2a7c38e836f211e03d45eb85f10d3a2904314809301ee3d1c8ea876b185a12547ac4173801a19d45959171084a21e454d8aaf15820e6419e8ee118ae08c407a82c517ae17c434e8a530c5203dc0ab8f47057e47543b584a5155e27dc4da8a3307aa0fd461690891eb10506005800d10fe21e409f867522e2364c212814102e605e644b8a8882e70034005887910fe04fc33a9171084a364c0a0800d0cea45c421287db073205cc40e833d066a0d0419f899113a6283c5508e5901620a2413f88b1116a03fc44a88cd07bd05ce006867522e210943ed8173128e2a820b9c399001a19d48b88d93084a1f6c2d4827f06da2d6c0838231128e3b3410582c51f3e212437884a509aa1bec2ea872f082a0b8452d41418fb62a6c5688a3313ee2abc1cc85a9067a31647708c571f3208c408382c50de2129426a85d50e5e29b417081bf0ac23cc209fc00d0cea0bac24d8b1925aa39d400b8f2f002631347868931124600cc00f8043173a00bc89540cb8c7a2d22017ce59005d002e09f800b15f6003443f887916022c1c3b780cb02e6050414341738196091c0058afb001a21e4583887f160204fc0508675078a05dc0bc81728197002c57d800d10fe2c0443c8b07019605ce1168af28197002c57d800d10f22c1c43f8b010ede04fc33a87e510e6032c2248286828b06ac0bf87488197003433a813f0fca21cc005887f10f202840658eb31532051430f817301d21bbc60486f101e20ccc2b9823104020814180833515061e6424f9327230a104c17243018016003454c8a6b072a19d409f87e510e6) (ReplayFast.packedGroup 6 0xe645858729049609f46de876115621524291804102e21bbc02080a109aa047406980d51ff913562528ad309aa16c428785fb1e72176236cc32d0e521f2403c86d90ec21adc6fe46d9865600cc6b980790e52154235bd033213901760c7805c8d6b09443948efe8ba718d457045098faa1f4c01944ff9b7217aa260c65f15bd12862648da4883b1c6458e88c7169225a43c48fbd0f8620fc1f1c53d19890e6e394825a863b2a8419e8a8c845b0ecc6f442298f4233fa100c33f0682227428a8dca828b17ec02787568227130c089413f889e11447ed8032819731fc3b440a790c20bec43240a58b56029a015c7f708dd00862288032803f3cfc36f40158eda2aea009c021189a005c01591410026005402184ff0f42029400f86f517be0b141f1814522ca3992019c1451cca005400b8013008600846268bdf0056450416283e3014a007c3b680331a4502960159141004231343e88c34807b18f43bd883e8057004c5ef8015002e3cbc0108c4d005600ce3d08c3480571edc4314021802e00540098f2f17be02944e08b55004245044328863019604fc895802b0db23dfa015c6d700421ad40098015002e45045ea886510c62f3c065813f22562f144a1802b0f8224c40198669163a1074100803d124608a44b785a11e7617ec7bf903512d61ae435b80f9113108a601091410d6a48140a28e650e1a218c3e08bcf002e00540098033126221945ea813f225619a445b88e7117a248c11483ab1f323b3c0ee88b1063a11b2065c0212282219432d875f002a005c00986b5240a0514732870d0042450443180cb0db6207440d80a5083a1f045ea8201179e21947b886d7008624c401e892300662f14334903512862c7445b80c30056245446b8d57021208a44b785a10a12121c4428c7b08fa39d431e851a8453011c94540cb8d6a481440d81451cca1c341d5802122821b8400b8013002a107443187c117aa08045e788650dae010c498803d124600cc114912b1f322f142578669128625bc58e802b0b42142444284871cea31ec1e580ca845300848a08865027f196c26040a58d6a48140a28e6507561c340109141002a005c00980431262248c0198f2f047610cc17e83731f02206c1a08ba1014a218c370865b0ba606ec3e0912b163a17a444c84a912de17b420e40a597ee1efc2b586e28043002c50e85ab002e005400986b5240a1ab40058a1d004239d440f885d028a39944918033027e45447338bcd014a33d431a8228814b1ab4386839b0476325c1a0833f014a2fb42b6847312ae1f1209fc017002a004c35a92050d5a002c50e80211cea207c0a28e65194a1c3449889230066083431a8ffd20be170c24886cb027e211a010c017002a004c35688251cde008440f41b3842616dc40f4145828a45040058a1d002e005400981b30c6a3fac20e41b3828a45040058a1d0b561ad4902825f002e00540098931006606cc4e08cf512a208b41d1802107e212842e241b3802e004c00a81b312a20cf43a441b38d6a48141cc8747028a45040058a1d0b56097c00b80150026248c01983c90e9200841a0833f0b8a170c30b8613030211d424b8de71142225446e88cf1152057c073804d03b206cc09d4749828a45040058a1d0b561d240a29141001628743ecc5ab1b991d1e00a801700261d1c3ec89b68e8f05148a0800b143a16ac00b8015002624c449180331ffa170c049933f177a20fc4218cf505a2150c45888b511b224bc7dd84750ace379c28c8747103d1f660a2914110f210723a4cc4d0e92207a0a2c017002a004c7978bdf0f6e0512383c54511620b3c67045d58b62197c6e585d508ee14620a2c015002e004c4318145132e007a0a2c017002a004c019892312621ad490287071cea1dc442e825f028a08b422d47718746083a0a2c6b5240a1c1c73a88630ee231343e08bcf10ca005c00a80131262248c01987e71e1a0e643ec8951067a0fdc87e844108d20f545fe87ff02891f6635a9205002e00540098931124600cc3838e750fce3c341cc820f1cde219432d87d907c610742e787ed178a47b44a147ff96b603fc40e8341067e375c2ec47ed90ca196c3af47e78e0e39d400b8015002624c449180331e5e2f7c1c3838b0762083c73747d98fb23f547b882010ee231323ecc017002a004c7978bdf0f6f109421991e28f33076c50a47079e5e005c00a8bdf00261e644e08b55002a004c00b87b7003e010c5ef8cdd0df21c1a3dbc88508391e6620e8799189a332c44282008f3330d42198cdc8ee3005400b801300862f7c3948cdd0de50a4616982908ebf130489547578b421cd42864749802a005c009804317be0b1435783e28deb1ad49028015002e004c0218bdf0df61c1437a8c4c8e0f2f5462646b58e0e450400a8013002e1ad400f8f2f17be1d24219899710c51d264e08389132e1d2a383c87d0839056e0ad91f08dd316ac24b8fd88d7b1c946fe46b5910e1072351c65f17411a7603b82ab2189049e2f68bd2822717d402783bd022e044c09380428d273b84557833d15351a4608b8113040600fa33ac5e103a2089a336c0e10b8918ae85b86f48c4f38bc72581172271188e40e83a706ad187e50d800b146d18762d59001107e170c168818b0a8622c445288cf0c3a039c1a78f63103d187605f8f748bff001c05e910b1df217e62b385188aef)) (q (ReplayFast.packedGroup 6 0xf7a0aacaaf104a29cc19a8821155a0e9412f868b242e264450789d3117e32c41ac8155031603741198b3b1c0e386c3598f631e9a0b2410a4233955e2094539825f242e208455683a5066a0d6406e868b117e062c4c88a0f13a61e0c09686a91ec608cc7a686d0917f209490b89a314e5222647c8242891f390436786cd0426123a438c5ed0d350e562f88df085c30e541704361804a0d8242dce15117d0dae033836a90b321746f24839871a20e23c9c6ad0f25007e356801e852f073414b48558e2226f2065c7db01951d661d0875890a31f6c604425582e2095237ec6fd23a105ee37e8c5a82d71f6c3b0407982d601e20b8c17100f1047e08f807881d703ac03c417782ee01e205cc0b900f1006e00d817a803300640bd43a987523d7a427c63514c1213626385f50bd121260eb86aa908b2c2c85484d910c51fbe85490c11a6d1ce62d58ec08e1316ac319853b0b851a5e3308107190519564308d9f2449136626c8b0a819f033c53846018cbe43c22ddc7091989167e7c68aa48b072c2c85488628913214c244452187322a5a0b6c16d00f1135e2f285eb0bda135a251c5a91795122601987dd18110cce2f68332877f119c2348caf1e050e4640c883f0b761b32065c2d901950d0e08c834283cf079c0e2882315021014035837da0022b6a1b0c6170c26060423a8b3e838b36b41a48361160a28ac4f789ad10422c0c6a38adb038a4b5c0cf9181152d0d8643e8ae6860b1cac2658d74856b074c42242238e5604920f3c821160504be5718e3f15d903a628486f2819f10cc54340a180d61cb4097904917d2002c0e2806b0e5a03a40508033019e208c410800b12da055c0f340cf8e5a0efc2fe867301e225b431282b5019e4262050c0e9077e01ac396800b01420c142fe888703c219dc41184891dca0724111430580160714410860083cf13cc0f3412f8f4201ac0cf800b038a2132092c58317c903a641080e900160714443860081d3208c035800b038a2084074819f025e2d1c7b98cd5024904be5278a550b3e335c52041259ca24bec5434123a3be3a2c5818ac108f61c4c36640e981d201ac09185ef0ce22f5c2518b9e82472084005888e81d3002c0e2806b01d2049439681230dde13141608ec30462208c7b98821025e294c54d927f07222a12097c00b038a03a40358123024a1cb437784c505821ce4411882123be002c32a4123801601ac0748123024a07143d0812f06fa13143f882c0825f01ac3968521001607141b087ef014239c2092c06b0e5a002c34b8be90142027c3f741239042002c41181c515d6212455283fb14f503a6035882110461cb400581c500f203a41258b770de21fbc182879f013e048c99c84cb024a115c4248f7315d60fdc097412380d601e4125872d109e17bc5c78bd700a6048c1dc8294909f01ac396807904961bc43d0800b038a049422b884d811e1ce627988628a43002c29087389093477c4208aea8e731ce461082ea908f134437747398afa1fbc39c809f0dcd20e62198466906f25fc52a47878f0e3d7205bca3d016e29c23f1c7e10fc600ca41ad073150120561258b8e86130c2474381a5076920362168aa281a7034c03c411b95620cdc543403f823600fa2c1c5f30e56132c74c85830ce91ffe2b3829d120a24ac04886650a691fb63ba8a668d731ae440f81f90dc11f9e55e8abb25be3f52315c62b0ddd1f3e197881681db03b403c457f8cfe15fa340c583050d15fe340803283a315fc0e880328e6f094439487368f9b22f43dbc90914290d763e687cf00650ca64d9835900220d7419d84031e99035e1cf82190e061ab465486d113660d642a18491103a0ca202ec0e3074e1e0c06b85c717f2207402e40d781c60e9c00886cb01ae0d740c78f4c8f271bf43d6918d0ff51dee35686b30485123e44c848f16911d7e3ee8d788eb310146704757888a3e1a136c3230e2a09b21a5c1f90dfa1ab4319863706d622d47a68b990da244dc1a6834a86d71bf48e8878306d50d2e0fc9137066a0d2c8d882408e930d442e4474787d60f940e5845a8deb1eac59646e3889a112c019468f8d1e00ca0aac33502a910866a184208db30acc1f5443b8f8210ec4314291a13a1d9210fc21f05224ab235bd2f1160d1a86268869b8bc619e433ac5e70cea178a2cfca550f4a29322a8c22b044d032e3ed80cb0589010e2a6909d008515263ef803284ef1bbc13c86f882cb17ac2f284cb0c0d02763888ada8137074c68340998f4a2c0203cc099013a026c01940438eb21bba020c6b5153a1ca43e48b0900821e3c3b18761191a3bfc37780f10462092c2418043006601e403d8c7f02e2213c4128a87066a0e6413b83e680f31ca4020878f0f921d8c3b08eff0dde092c64680f1006601e411886b5153a2c241cc807d0d3a343455840798906010c03c807702ca427463f864b262a358c31440418082223226ac7c90f22205c2a3876080831ca43e48b09008213543c8859f102d1356584888500822c2c3948c8d0a921dac66188850e52010464685490ed61e4c65587c90dde154401992c709a9154635b84d502d218b22a4c7c9102e1a8434d85990066378c2a844d5961639845704041910a20544068040823b0cfc7a6404186560cb43e486d900fa01046ae803280831f2439486f1065a1f2436c918915c201f418a86b5153a) (ReplayFast.packedGroup 6 0x283c4e9811d153e094c09a882514e61c5c24b81f50b863cf42e380dd073a0b244e98a0f1322047454f86a9155a094c09a882514e61c5c24b81f50b863cf42e380dd073a20ec10d87e918e61b5455486ad0f060b445538aab0d16268c0aa42c991623d8c16486d0873b019c2a2853d091e381c2a741f5892e1c5c40c86d1185a086410d82131bf222a445885450a7e172c27880e3009104d609a86a9104d04d655782530d522ab408e8a9f1322283c4e983490e2e125c24a839d0c622a9431a8aa300162ac409a85c71eb620642d691bb0b5e1dfc3c587750da24b94338803100d22aa489b852d0c5224fc0f692d320b217ac25284e8826b2abc1ce86351546002c55886a9155a047454f8717092a125c1298991141e274c0fa88410efe1e2c45a8069169222b449f9059202613a41df83ab026a01221dfc3bf24a210d46408bc883eb035431a8aa300162ac408e8a9f092e1aa4556871704a6264450789d307de20f470d86cd04120b340fa881b0d620d9445a838b113a02ec06c90cb14820ecc544439d8d522ab408e8a9f0e2e2abc24a849704a6264450789d30b8628342e58843103a16ac2d685af0f1603542df83ef154622d41048031001622741b28a5b156207bc1c583b11f022a22129c11d153e094c5398825155e125c31f930084a71aa4556811d153e125c1ce825315490e760728393066a410c2e542538d52047454f849701ca2ab454485c70b9616ac8dd818f1546188c4bf421587260cd422041fb8f7e2e6a0aaca5b0d6a2a2208ec11d04a62a9c3938aab073a132c0aa8a73104a2abc5528cb508f213da0aac39d023a094c553872715561cbc52d86fb0d522ab44c88a0f13a60d2478483a5104e07ec41d821502aa29047188a88873b1aa4550839d0692226c413439d954204741298aa70e4e2aac3978a5b0df6137c4c88a73104a2abc5528f9f073a2ac4251830e84a71aa408e86d7048e2a8c37d8aad1322283c4e9825314e6209455786ad0c6a400482f883f05a23e7c552887f15623c04928809310ca1994490425384a6296c1ef887115610f7e08e873515561aa436b824715461bd41ef87ab15421294430865b1ada2a92129c3490d52047436b824715462ab41d28aa504a621fc5588f01126a0c66332831884a70474354825f0dae1cea08ec2531542047455386a9155a264450789d3115e2ac4498892b14e524c64988aaf04a6226c55049318d520d2441d8826915f094c550800b154616c4552811d154e0e745398951155e21fc5558f9f0d5a207c5e6834d10810e760058aa3104a2abc31a8cb510fe2aaa129caa5023a2a9c4388ab10d522ab44c88a0f13a617b41298367073a13cc35686ff1b1a196c2f185e5094a03d46c490cb115e08ec11e8f73068220945578e5501623ef47a691370da1094e54485ed023a21c44988aab023a2a9c4388ab104a6196c33c867d1a662fdc4328861014e42c421284370d522ab44c88a0f13a625ac4129125155e296c0498e55083925ae442882684a717b408e8aa710e22ac43548aad1cf2178c2f284a50986048408f90b104a61bfc6338aa925960d74104928d0ed62e0a498cab1154e1fcc3d588610cb6062e0c585e290e32a9443c89ab155d0e7635483991559047608e8aa5099621c208ec11d126108a663885c31c3e3d3a08ed1bb023a2abc1b388251ee625443548aad07320d9c55884f304521fc208ec6a9155a2a841cc83671322283c4e9883b012604740058ab109e60e744b58d1d0fe236347058129114a22c4473896f050504760498991141e274c55186351ffa3dd48ba8f430c3a036408e4931954224c4557889b92a22ac44128a73154a1aa45568991141e274c4b985a90746226a4a8c879154924c65508aa5126226ac5584931951220ec3548aad10ba222c4988e0b094626dc43189510f42261c52d49b79322283c4e98e5524a1254654486a9155a024c70585a90dae264450789d310c6083c1e587a111621bc43778257098a02e47b189509357002c43f8aa3133f18d46d449978862076423647218e4233124c9c4cb252d261610981fb1e3125fe80b8a4092f73d446e74973910a2aaa4b7c56f05de22f2389c7130f06085c70d496d97160e541268db88bff16ac30b86130bfe057c0468518887f19f408b8126873b2abc5568a41073a17349258a0f13a6320c334866712da2c7421f8b95093d25b65568a41073a16a44ab8e0b1322283c5a4896b88663b9a4abc63f0cd9254638c8901012639542518f7f20be22c45a488b524a2249445e88e310c60bbc17c8e2508da09c410681dd008e230c0988007128f12ec2ec4943812600f445892511f8a218a49ac70d04be29cc4c88a0f13a6485c35690bd19521b4458e854301ae08cc24880e519a524ce7d289208f6f06243db492b904a24ac55749319562264450789d307160e8c1d58a7314b620945578923154e24ae72b8e55012624044904923a26209443948e3a92433ef48278b4a9137244c38884a31e3222fc4808b1d113601943c084991c3a123a489c7830802086c7938b3a920310dc68d48bf8f66194a44dcb491c26464419d889a8d532a944438821155e36b45988aaa8c3b18747fe468b874a1c6470386d1234225741688e6c85930d4440f4233867603741ac41fb903220740fd4215874a086464c8c2f103601747b7418b894a)))) (q (q (ReplayFast.packedGroup 6 0x12dc1cc881d09ba34143c490e903f630fc2208f850162412c649460b8f1218ec30580a710ca10dc2e545bf90760b74659883d00261c5c8db8d0509ba4c845ec8d810fe607ec43087b510ca1e2c21b83d7181e05522acc5ab09190f5e26e801310760b7465987171a0a0eb40fd932117b21e246c087f3144e2d24490904f121610dc0ec886507ae11b2293c68d0d1d14163be8d331ee23c5c63344f98026341426e932117b216fa26ec8af002720ec009808785ba32ca009c83b002604ac24d40139076004c25b839921d202c404341d3864a11b2043c01321d21e245e7808700fe02042e54087802643a441d84b70732412c3c48d810fe62f645a4893b20b2238c458894911b220ec00984b71742196c8748bcf10c64cf41cc81d30116021c7c282f905de207419e8341067e2844233846d112a057c07a883d03ba04c407f854f0cd6049c30c84f708ea0fa638b84f083a720ec00984b71742196c8748bcf267a0e6436b8bd90f1236043f985cb1202409c0dd84410a9e11b45088341067e074c59584f683a700e44588b4911e6225449d824320b21c8c13284ef08e613c207eccef0cd5004e009854f107604ac24d80fd0f12074c3f6847905ba32cc391890107d2020418b843508da02c443183cb05f21ef413889a9008e22ca1f4c4a312021e241f48e450b950fa6480854509460cbe04985ca865718d463842dd9b02221c99e41d385ba13e2095cd8110fe4cf2009c2dd1076004c095849b10e60d9c8968dee82570cac268801303a604841c482510fda1bac22b83830256129416e80fd105e04841c4823107060e2c6c0876b107632cc19783df045a474c202842d04aa1372197c723008e09c47b684ee83a704ac009832b09a6129407e8d81107636c4019838907020b9c07a873b02320e2c37d87250e520f7c65987ed008e4484277813b1cd214fc5d781d28257004c19584d3094a03f46c0883b025636c4019838907020b9c07a873b02320e2c37d87250e520f7c65987ed008e44842778bcf10ca04ec29f929103a706142e5412b865613440098121071209443f68457017203f4432865b025605c4293412b802604841c482510fda0e0c1c58bcf03524724058883d0a8a04aa009c32b09a6360441d842507d2004c22884470936074c39487ed08f20cbc18b8dab2391074e195883b09a60fa400984510936072c0e98121084a134407e850504a2095c3f680b90a4f034c06a933d024206a42e6836710760e540ef83df1966448408688d51ffa2f3c432894d0cd5141616e86f087d3109416e883b05ce0964227844509361bc4197cd810e5220ec23c80b123922f3c41e8545200a172a195c2dd267a0cac2f58e870cf219f4009432b9b020b7418187ed01fa20ec99e8479110e32cc637903907be1c8c02380f50242047c09d86f91d0e08c400982711b921194293900109190c0e39482510de50b761818d810a120b742a7933d0cfa04842f54303907636043e8849b0a120b742a781210f421bb449842dd907636043e8849b0a121e843ba8863165a218499e8425091a196c495927281fb360427b80fd056b1f4c25040fd89ee03f441d8d81098a1c9c113832b0a9e0b741ef933d0b4217ec15a8505090e340c63d86310c6a4c1424642b5898a0ad216ec83b1b02131439386ef0fa2126c195854f0faa1e84113830302522cb4028848d10c24cf432d85931a0633b415a40fd9b0213dc39380fd05ba14242ac803285bb0ad46c0872718da111c12a42b583520cac2a7883b060611e43f68d81056a126c3e88da4856b47242a2883d107613746cf842d0cce02c4095c467062e172a07ec4f710e220ec18187ed1b021c9c3b580fd267a16844438cb302560ecc8e982b508ae0e2412c86ed0026205c19782d305ba24cc0b883e8926710143ba8cf715510ad66c085fb0b421c9c3b58933088e0ad2499c509214e00ca15ac1e103a64a0c355412b9b024cf42fd85a110e21c9c1c1838504ae2f8415a81e1088e1aac0a7863101d64bb207ec4f7267a36042d0830307be1294195854f107611e4393876b1266205c43f8315093616a42ec8ea112ae03f43338e0b0b9610d4236846702564caa499c871107636043d087d10dda126c498c74b071121c6195854f10e2129407a903490e30cac1818d810e4e21c408a80510dde1f4441d849b01ea153c6c0933d0b26107c2438c7b1fa618c4967848c90e336042848da48657360439384cb18da0cac09088708657132c2f385ed26790c0e18191530a9d0c0e6c084f90fa220ec24d87a10ed60cac0d483030762474c1db83df183e15144318861084a10d43338c370b9603d406f44f9930e3602195c3030772094486e872700661424195881722361684446828722010c0e12890dd0e4e34945da81cf0066142418188331a8213e440b492b82ea3cd48ee8628915f1dd4577489b8c6a1872438c509108e047a39dc4d109a60484101811e864f0cfc19346f5876e1bd22a8c5e70bc6045c2a8469189a2134c34846f582322ed22e5c7750f16324a2dfc7750f16289c4908aee812f19a404b454f8eea2b2a27bc775157511e627b847914d913de3f6847987560e7c6d68cb287bf1dd4526401b8036072400c401ba5a6072400d43bf89a6178a164c8b1025a086c36a425397ee1efc6604155a09e24ca09ace3b070104763548aad1322) (q (ReplayFast.packedGroup 6 0x1abc77e461f86b6187c38ac8251465187e1d591b704160fbc1b283b307f2282c31a84330c3d0fe6030883e86fb02b40578eec86b71c5451783f9146602b4057871912e602b438a8a2f075602a438c835b06f91c5641187148b7b16f4519471587f228cc308ca070b7b02b40558405073e11ba1fcc3f907f7208451743f987f228ac38a8dd287f32204517871907560d6c05680a906fb09c41188efe86b71bec1ad8a2f1ba61bec05680af14660df4393897286fb1bec7688a1286b71bec6d687250e5620845158a1314661dfc24b8e06846b048489d41c58df244ec1c241b5961647fc7a241b39d6208d45f6856d0971060e0c1863b0c7222e20c1c843107e10243c488b8819317b44c9406f836616fc0378b0906924b241ad406f9f160fec421806f066e10b49498bc303e2060c361881f0c2201bc7c582cf07f6210c2a281c5004e22e448288a511be0cdc62a92bf0192058404581b5136d0d6e19b806f07f6210c7c586c3246a207a0a5c14b029e17ec02a41fd823e034a037c33707f60d6c42185bd066e3e2c030874107f60d6c1fd8843031a3e2c2a28025038a0cdc78f8f19114a22e446f8905257e18d403783fb10863e2c19b85bd01ba207c0b081b525262f0c4bf81fc836707141fd8337001606cc7c588430a8a252c1d18b93170e0d5c1fc82cf114a22e446f890506fa353c4d580bd137a268c0b049bd811610ac4dbcef5252526ae1fd833707aa499c1798ef4934718447be494b836616fc7c5877f16011dc64f989b1163d06ce43f800b15aa16fc0e283fb1f16210c78f854515d218ec4f189a1116a0fec19b83a3113e39b40d945bf929616fc1fd877120022b823b8c94b107621f43b8494b8b7e252a4bfc08b02c11dc61b48cbc8b7f2cbc216876b25260a643b8806107f640044bf85bf00d525fe4438ad492e73bb451541c5997a18d450f8a1b12e628bc0358887112e07124b9c6351436287c1fd8337183a27fc4b985a90b7a285c1ab90170726282a4b9cf8b066e207c361889e92d71c8c27649519f7617224a5c00b011d24d60cf806a926701d4019493187322a72495c3ad14a923561669137116200c449280f925521762459c4b90aca15ac30948af8d663daa438c7a710a920ae506878118a51fb635788b9116a241444e847519fa1d543d4829c8fa7229445a88df113a11d47dd477d82320e2412c877d00651ede8e292e907051df62f8812a8c032184431860108851bb631a8ad88c17308c52f42a7854e1d8a28ecf150d5113d63b187670afa14ba1e2c3e509ea1d1c18686f084ab0f942238445006500be12a86ed057636b443e802e85771bb412a887d11062c2a12ac77d0a3a182c41587a105760f1443a8dad033e1bbc378906d181229b44f284c504ae114412a86a8827f04fc89843c58dda0f1215dc6ed0f6e20a44108dad180e142c15d47cd81d6034a28ed25b10ea1edc376850b24b6002c1b4851c8f6f079c37688211b5a1edc57f925f16151ede30587a11d3e21f499c460b83ce1bb4347877d10ea182a3becdad0ee32cc40f3473b8b56377a376c1e70f4a20843768afc8de72b6c3d28ad88ddb2cc46d6468fa0562bda305caf516061e8c57e45cba1522bd22dfc7c90ec516d624886d08b6703b406945598e5e305a27cc319117a3f1477d44f78cba198446044dd8e5e2fa2153c2a72106205a25bc7831675126e5d985ea8917196c8b8447996063f3457e43df980225b21ebc7af23550cbe31a8a8e848f0c4492a408781c6291a030c83b010e004e99e8d811076004c43f849a802720a426e80131a0a20ec03086fb048e094c246831920ca13e2030c06109ee360499e85a109ba004c682876b10760cbc23c90e50126094c27c8437204e218c23687a11ec10cbe99e83d7075a0cbc1ef43d789ba1bfc12f84dd19ca004c68287891b021fcc9908253091610dc1eb85cb07be018c02b840903b61f32245c4dd19ca2f643c48d810fe6082c058904b1692172c48581d3a04e074a1ebc3d704be122c8e9806109ee360487482dd2679122e0098d0509ba094c9908ce517b21e246c087f3080a307c8db8771086e172c45e80630f6d0f5e26e883b076e0ef425b90e923a630fc6c8432f80c213dc6c0883b07160e641d184b723a60b7602781950b4217ec6b8850f08fe03ac0888150825719f46f94061891604ac41d849b00c20b7465984dd065e10dc8138f7110ca1994246933d07ae0f7c80b8fb108d2125c2a7c83d0b850f5e095883b09360b74659832f086e1e2c26e8f71075a02c41eb432f89ba20ec16e8cb30256126c67280130e2e34140fd8789065d122e095883b0936018400982dd19661c5c26e8d0517b21e242a784af1d9a207c72b894b0d7214146338901199a355458e80c3122a226428d848b08f9018641d80610936002c2ac45058dc20be436e40618026341426e883b05ba32cc38b806117b21e240fd868f19ca16cc42182d10812172c03f84370a0a21941eb865b07be0e5499e45b390760b7465984dd00261c5c682806103f6182c246883d19ca1a3c99085cd267a405c1ef83ad0b7e46dc5fe8155886e4012030c01310760b74659871709ba34145ec8d810fe6153c25785b10b6616d4246800b12964c8403086e109360be40fd89010f16355c49088c125161024456884300920eb40aa468f90760b7465980130e2e) (ReplayFast.packedGroup 6 0x24601a805701210cc602b88a48657015c45c406980ae01a218ec05711690c4e02b8b488613015c45842c380ae355a138c0351865077e81b8e8b08f61b4209cc80b062504968598aac81fb16ac4dd40c58e5e1222060c75f0a91022602b8035067a2ccc69f84391bc23e14220856f1ba2024406280c1120a207c69083db05861d32042c92d097500ee31a8ada80730c7422040378cf219f40194035861227cc0ef89e7024a02144e3808913860eb44f18a570662272c01b89cf04a20ec45f19131024200d44eb84cb1656446c0e286790a121e7a01bc30913e604944fd8039006e00ea044c085138e04944fd830913e6077c4f38039006e295c37a89cf007710cc5084035861227cc01a803b0655021618489f30e32295c18489f30756021476c89ca810b04944fd808513a600d401c81df13ce0c244f9803b190e10b44f788630f42392c4eb849712d5021602b835b139e00d401c826f04e20b1c2e6812513f60224042803712e20df411689c3027204ec070882513ee118c23288651082210c800854501f90df60ef89e7007200d42128445088e00cc64384d313de14248b0849a86b700e409289fb006e312a198c035006e3bc2092c33113b6077c4f3812513c619ec59543558e5e132c2fa8550824b049400589df0b562d644eb41258016277c31a812513c50cc62e68a5686571c5c726430993c6221c44189ef13ee2cc441189ca84eb19e41ca421f876e30020efc1df13e600e401d8d8883bf087c4fd827513de13840ef4275910e278a10fc87d13c5077e41089f6824b21e44fb40b7a39611641888308815f0acc155817102ce148c03e40ada13a27b2055c4c115a102a641086850e5a02ac6fe86ef03ce1f7401980a90cea17bc2fb837d016e1a1c76389dc81531cb405586ef0f42067c05480ad011d02ae41080a9033e208c6d6808f0e5a02ac05781df1dfe08c4092800f217e2c345468a3f151e038c19541df811e079c092800f04e9049635484f30b7e2a6c52987eb15a102be05586850e5a134426981250066014c05780b703be40c4125882f224d02de0cf88211046079c396812500a602dc6d6868506fa003c1ad8d0915d64bac125821f06aa0cc499b437d86d232d4575435ba06202dc00792a51a122bac97580d301aa0d5a057c6850066067c3968eff0496208481881df0f92208c05b8aeb09fa208c6d6882120e2073406980d50842342428e40ab833e02a4342872d015e1bc4118824b015609e6443882115d636b42df8c1f0d52003c78840ab811e079c05588211b5a09d400786a90b7e408454d427596622b7c54d86a315a102ae055912e815f023c3d087c90fba00cc05580ad8c02003c3f840ab9042045c0ef888e815321ec0f3887510fa36b4575800b06d21dfc4c1408390462a12040c52722d501fe31e8dce80b7015c0118ead0099016602b8023006a2d2a02bca1f015228bc03f808100b2020c02b805b0156352c43e8883110e28dc51984e1145502ae0548a2f06b6280c4118a07033e282c0558a33080a0e348db40ab87f602a650f80a90e2202aa054c0ad145602a451b887f143d02b605680af04e9082e38287a30ff502ae0558a2a815302a450585bd0866082a055c0a9141616f405680ab08da10cc43f8a3684eb287c13a8eed146509d60548a0b04ea10cc38a42758b7a082a09ec07900f902a62de80ad015611b4212813d06b6280c05480ab07020e241db8812827b04f413a8a2a827b04f450385bd074a28cc4428a1e84eb01fc04080590106015c02d835b140609446a5813d140e16f41d28a33143e1c142778714827b0d6c50183b1027a0df450f413d943e09d413c8a130bda04f40908611053719e473c4279815202bc24b83e884eb187c4ff85bd015202ac98b813d93fe0d6c50183b10b7a02a4041808100fe016c055805700b22f8c6a586ff0d5a04f406a870b06ca20941048ba314664234118827504f228ac2d0829a8e1716f4392461f93fe16f41ad8a03015202ac30f931717c5187e5098083010201fc02d805700b2352c38588048c2316f41ad8a0300664494212820a89df13bc76b45bd943e16f41cc8a0a8b7b16f41d689fe8b7b0e2c1be83a3140d13be3d0835b140602a405787ab1446094437c8be9094a1cbc2778a1286fb16f41ad8a030106020403f805b00ae0164308861f0e6a1cbc5158d4b06fa3b5c3d58a330e2b21e451b461f86b6280c16e8a2b06fa1c52308c35b14061bec16e8711145516f650987171da10d6e2de8a2f075601fc04080590106015c02d835b1a9616f4517870d015a02a40558271046208ec505861113fe11b4212861e8c2302b4055846d00fe020402c808300ae016c1ad8d4b015a02a42de8a2f0e1a184451982710476282c1188425074a281c1d983808c3f1d0c09d46118c2216f430f8a2e902703d47fc4611904a281a1d2c405236d0d6e2de8a2f06b6082438c83a48b7b20842de8dac874b0eac715435b86b6281c3088a2f074a187e10c87191c551846308882114651846308835b86b6208c517435b80b2016c03f80810106015c38c835b104a28cc030861f01aa20a464980ad01520df45158ffd1eb6286c50f8a131f82204c3788231075609c2409c7a10a1219dc409472587de46da30fc7150c3e27fc1d780590106016c040805700fe0d6c64980a9015604f403083f90e32))) (q (q (ReplayFast.packedGroup 6 0x22dc23342bb8dfe412c6238b82834b0c6478083a481e303c40d2422386421e1a0f5c0bb06dd054e0f0811502a5068624b871b1b05067e41a8a7e8337039c24488ce819300a401285c8815b002428c8fba815702f40c0815e81430c844e64083833607aa007c5a71e1e223c041800f0be6032444185ab0142208c54280ab033e2bd40958dcd066e2abc14d81a08157020c0078823150a3c3c54d84d9066a0e34422830515e9028600780830446020c4118a8524de2c0c536800f0192220c2d589b515ea3c647bd806b8dfa32c424882db01ad003e055800f1e1e01ac411922080d7028403540ab9e1e2c2c0558ad11e1e220c58580831742367c596886515362abc3d085cb05761094398872b10463af483684c5015a30245b9838f82e20f9a054c4990c6631ea041c8230105029618c80a707f5020e5428083071e0eec052805524de17f405485f7023237a458b8df1070a384483740a9877202a45608f0f16162b440558c8f1d422bd425286bc8bfb2b04536871b08f626d45818cb10da234b438986b305b60e7c40340a581060e3c1dd8f0f0152220c5608b0b033e2bd457580a50bfa0d0c56845a7910e2baa200c249114d0ee64118ac1077229b438d8afd24de077a1dcc083033e020c1dc8f0f0152220c5608b0b15ea47fc0528ad1071e17dc08c8df10cb6219a1c7c823150a02a444185ab08f63cf452940a9810624d45368823001e4bdc35440a181520282041ca9b01060e3c5368823150a02a419a80a11d162e04441438f9e1e2c2c54d89b51b5a0cd41c785a7001e220c26c8aeb110e2c0c1918ba10d7e20e433286630802100c1fd8cb10625169e6d689e50d5116762ce81dc81072a6c041806b110616ac7248af48b3b0d6c47345978b1e01a449f40c9819201aa286c3070b4d133647f83fa8797065c00d42db81ba039446042a18936222214ac4e90fea30b2149c4cd1a5109ae39a859d0a1d04461db81110709099e195890e84cb13242cb850c838307040e4815284c30a4c16d8294841f23a40ffcae111062b741d5808d086e240481381ff10ca11b4234883d0376083c1b9836f04ce098440d86ce841f220c56e83ab15c210dc4ce8901011a07fc813846908da21940dd820f14f220f45628a8f04ca291c948813704d609a42e086d484cb17c41d9834283ff220c56e83ab086e0f2c4ce8093158a083c43281bb204e11a41fb8fb50662233c18488fd0cb611b4431808b107e253454789b7103220742a48395148e4a44134826503fe1d1415049b7933a0cc44678313124e0cac3d085c51eea2b144418add103602fc45d80e7001207e40f99291223e09ac55a84b90dc2392c56b494d875611b417e837306de152413283410b8a04ec07348e991062b741d5809315c22b144ce89b70cd620a44a9894d062e339421a88e912522b5c1e5886308da01a43d081dd0c7a392c41f8ab50a7e1c8c6fa49b791062b740498ae1133a218405383a5136e019c01e841c936f267448e42dd8e6a0b72441cad5110e208c53c888315be2cc456d49ab8f620fea441c88315a9268e1898610933722fc0c14993917e0e9204fc0a3013e0a1a4c1c3e91732090232bc81d0cad05360f0810f029925fe45b830892fb028c3eb87ce92e70ef48b6497188922c4c5f3496f922a0fea1bdc37b01a50086227802092d70e9476e4103820610824b1c7ab082a218204cc7ab1ea61ff2017c02f0131257620983e092972c248be8af68133026457d486790ce0e0a4a1c125103d248620685e4923b395404983088caf195c2ec48d588c60fa2463c6ad159123062108308917b125c5c286cd059e22820c1c3a50611015e02b81828ee3015c3b84035806a015c46a482b80ae00d441547ed80ae00d43f647d3806a015c3e941f5806a015c0fa44f7806a015c27b439d806a015c1ce489b806a015c44d42c980ae0b2245cc03500ae3f9227cc03500ae13e2114c057006a08a21ebc03500ae0f5a345c0570d15123e02b8035091d22de02b803512dd22d602b803512410d8601a805706c1187601a80570c3922c601a805712851ffe01a80570ffd0dae02b836a8403015c01a82008aef015c2bb434b806a015c1a5405d806a015c02e412d80ae04b206bc03500ae035a194c057006a0ca220ec03500ae1072452c057006a28022eac057006a1752171c03500ae0b8a451c03500ae3d32383c0570e0d228602b9136913b00d402b8bf4913300d464e42e180ae00d41704895806a27e2440c05712c521f601a8c5c90f7015c4ae4605806a015c3024875806a39da016c057006a00b242dc0571cfd0a1602b8035050920be01a8f669053015c01a8bfc902700d402b92509017015c01a928a900b015c01a8c528f47015c01a8c188f3f00d402b8dd8841f015c01a820e8e9b00d47b1472d806a015c7e2472580ae3a4238ac05716411c2e02b891c8de300d402b8dca8b6f00d42db4685806a379a33ac0351e0500c601a80570061187e01a805712f9184601a899a8c03015c01a8f2c8bdf015c64045bf80ae375a2dec0571e2d154601a8e3c8a9300d46fc451d806a390227ec057006a216a277c057006a3772260c03500ae374224dc0351145122601a88a088cb00d444c4463806a2272210c03511290fee01a805716390fa601a805711810e9602b803511790df601a8057118d0d6e01a8057116d) (ReplayFast.packedGroup 6 0x6ac56f867b15c219e401b86bf0cb62194221880d0d8629e459782910dda0ac403046ed84aa0f2e1e583ec852319ec57081ab11062b7c53c8b2f0ed61afc01b865b10ca110c40686790a9e456c1c48383078e08c412c83070be22b5c12a85e718c62dcc1488ad88d871afc01b867b15c2196c4328443101a19e4361838907060c1c1af82548d871afc01b867b15c2196c4308865088620342a785e1236a2b643da8e8715ad06ae442867b15c2196c3618adb0cf62b8401b86bf0cb61bb454786fd071206ac15886f310c11bf612c8ca115ad1bb633d8c0515c11afe43786be8d93077423446c39b3e2a8a35fd0ad15c11af64418add0e321bfc530830315ad174e4418add07be0e8c56f8589904a29e22a7c86b242a2b8227ad32d09e904f619a8f84815f0ac415580af0066147c7d7813c860b220c56e8061185900d64ce8305041a153c01a86b116b914f63c4831289ff31bc8b084fe812b125c3bf80950da90f7e4418add0b12220c56e85d3025214f456a86bd04be0e2c4418add133a0f7c5628239079a2b6c16e8ab5092e1c5c63d91910c7a395418991b28d7b220c56e83ab14c1174e1cc8a8e8b130eb4523456f8d5a094c45a453d91062b741d18a78877700dc1ca42e590fe2b82108c88315ba0e644ce87110efe0b941dd823d067e435c5c18d3504220db421883d71a56102422e83130a76200a1f1c43107f50b963f9888315ba1c443bf899d0e4a2a8c56b83e30ffa15bc74b8cb50a7a0b922b7c88315ba0e6441d8a05067e17f47c0842508ba2b8462a8ad90fb616248b843e391062b7438883990efe0f8c2b18803077617f4212845d0ade3f422c4c79b056210762bf8892877732d431e82e5933a220c56e87110efe2cbc4208407073232d40c782e51f220c4c47a85d317061074121836d08ba10c43fe83bb100510764418add0e221dfc6918cc50ac60f8a172c88315ba1c443bf881b196a2104367818f05c90f8e4418add0e222674392839906ce1dfc6958409080e16241f188bf088617f420e881b05ca1b3a20ec39906da110420e86119fae0fa22feca05067e0db22c4c77f199240dc6c186af0f52150418488fd125e26bc3aa81f105390f8e65a8711073234ac2038409080a1dfc1f1881b067e1b3c7a885d287c71dfc7c887c7114a25844b48431062623ec1b683e3066f281412142e98efe220c56e87110d5e0e4440f42e591062b74166877f0e22267440d81f30682228c366416186ce298404383b721a634945628ad70f561ab436f923f02c106ae1f283ed0832006a05ec3cb07c901be1e4806f15be02f44068ae110f22b520b0c1ef130502f61f8888315ba0e8c234833706ae06141728467188a227c4ce83d3192207c40d580bd05d2240c0b088df06620d6c2c4887085cb0fc41e4888315ba0e8c1728ae1101a335c27e8d9e8ad31c3456b42e595b601bc43b8ade82c711243eb868105ca07340b144b391062b7438c86ff14c21ad456b448d933a0b3c19888cf062624ec184892f0d961b2441d848d0d861dd456d88a10a92170c2a785c7103e3c4405f830501ce10845628f65156a3ddc56b8569096621fc107456988fa2fc42b4851a860b220c56e8adb10820b3c4ce8331119e0c242d485fd0d86171c40f80bf01ce21fc1828ae08bfb1b2c42045f796562ad22a7c6cb0a9d17ce24886c50d0a207a04ac77f11062b743888391133a025442084971eb630b416685c323220d4c35985d3804622821e6c88315ba0f340118cb4879b220c56e877f0e222b147c68aa30ba608e403f899d14c2388c1848841107e101453c8f11079a2b8445f890109460e922e9c63f1f2a3f42103c1bf040d0f3642e844907623ae41c08d250afe08c42e983cd10e5176e1fb888315ba008c42145d395ee002c56b45a7837a320a073c5c72322039a271cbcb1c16060a205c7c9102d0ee63568bed0a0a260a0b1d16302c60e2211fc23f085e0db21d3c635133a18f4189438d8862003423441af88ce06bc237432f8eb2220c56e80e3133a171c24880e30b8a18fc31e83a708160c2420283571e0a07cc210431f8bda0ee2141c81306120c4c43188b711c60a0a0ebc23b1421008e1d5883b06d21c7c191802307c6138c0eb8467211e11b42f9883d07ee0c4c1978c7d198a238c49d87a10ac6163c2d39027035a06c42e9863519062a8c562867b2029075e1d5832309c61c7c1f1802310760da4318838d063e3cc463e83090626161c41e88e3127611bc0eb81af03ba17dc43085d30c6a176c2af858b1d422ad4562867b0bda1aaa2edc5db074917de49d86110ac2176e17b83af0b1d138e20492dc871b0bec212871f07560f8c19180230bee02340dc81af037a10c4237832f107a101c2028cc5061e0c2447985fd008e138c1c685db0c6a29e41168ac48bfb0eac191871f19d609121f1c78507c5008e011802704e517de17d84250c6a15bc1d28e59061115be41d83690ade1eb43d8856d0f4e45fc2e98ea10dda45c433d8ac48be70eac38f832308ce20f463e8cc50ac614f4202846d030e423c31a899d061e0c4c18e88e3119a169c0ec800d103a0d0434280e72039169e191871f03ba0eec17c83ae89130c4c6cc43bb8fea158c42083a5080e0c221d7c3af1c1d0ee6265872718da1a8408f85e6871b18d45234305875a24042518c7b074a204c41e80a710c6)) (q (ReplayFast.packedGroup 6 0x2b5c35691ac810f025453c8a8f066a220c56e81ab1aa20c3a009c1ab11062b74009809514f200d4015887915be10141ca8a47010e188c19741ab83fe06ac56b41ff842200d40158b2a835700d410885ed15c2083c009802b0f5606ac6a686dc835700ac01a801303562a3c1088ae117b6206c0ff8bd4842308ac04a8a7911062b7455a8223042108ae0098095166229e2111c3a31c26039440e8e72842326744418add0026083c04a8a79156a07d61d1891303e907fe4418add012a29e41d1803501ea0464523808708be30720d5cae111062b74009809514f20e8c1b383350866384c1b780f503fe06ac56b41ff806a00ac59581ff156907d624b81f51e7a171c2e180dd073a216a0ffc88315ba025453c8035005626742f285f1092e07d479e8a46812b07fc04a8a8f0422004a04ac22b006a00ac4128adf04462cac04a8ab48447220c56e801314c2008c6648ad90bb62a8c10780350056267456b822315c240543f1903f19761124792875b1a623fba111c2230f560a24049886310c222fc4d18f308473409c236422b904a08ac56b888315ba004c0158adf0422225c2708a8f15462b841d89015178e1e8460d422b806a00ac5958ab5104a2b7c04ac013012a083e01a80130056220c56e87050e3a17dc56b41ff904a2b7a0f6c6cf185a311c2cb409d915e207c1f4834508c500d60f68adf0b1202744418add074600d40098ac51f3207b411c899d1226216c78c8228813b07fc547888315ba0e8c01a8013158a3e6411c87f3133a019c7cd809d19621e0424c8f1914c21fec4158f3d21ae171c3d08ad701ba2fa41ce872f156907fe4418add074600d40098ac51f320f0c3f58335020a31140ff820f07b208ac471420f91062b7400981ff158a0e8c01a8335188a0f0c0828fed1f324bfc1078ae11f460fec115c7f311062b744ce809d0f02123a107c1ed061d07fe4418add00262b141d18035066a31143f58fed1f3207b456f899d0626238c0ee846d0c0a3e8c11541ed83da004a01ac013006a2b7c0f6c3cd0845074e0dc85a6806b209453c887915c210dc21a84331076220c56e8013158a174c11c899d006a244c3c081610626216c46983fb1862387c58a4035904a29e443c8ae1086e10d4221888315ba004c56285d3084a08e43f9899d013a244c103803507f63e5422e83131f36200a0b0d19101ca1b2c194403580262b1411c899d040e3ca41d283e9042608640b083a6802f10dc414401395b615041ef888303a62a3c56e899d0126005c2e685a900fe13ac5708e55123a128c4808813006a0a44458886510c62b5c17c8ad9116e0a0c25986b514c20ebc0094035920222d2009c88315ba298438c854115b60f7c00b85a900fe17340498013133a1b5c43f8ae103fe39542518291014e0bb401a8282802f220c56e8adb03a62a3c2a0899d158a3ed42b48a47002e2b5c18f8ab5092e1c5c0f688190d5e171c56c80d90d6a14747b48a6083db220c56e81d3151e2b6c562801715ae0c7c55a85411f6a024c0098c73185a0c1424686b5041a298200bcac50a823ed40e98a8f11062b74049801314f200ac37f86ad0bc212941078ab5060a31cc616857b0ed6123414081ed041a1e8453085eb0242047c3b08529002e4754892420f8d5a220c56e86ff158a15a452385411f6a2b6c1ef8093133a137c172885d1caa24741298ce5041d1786356888315ba1bfc5628569148e15047da8adb07be024c009899d1b1214142bd82e510ba395448e8253041f204c1d2820f10ca016c948457b91062b746398c2d03de12322b4c1d3151e00ac1ca40138a82101456d83df1106074c5478add133a307c420863f0c7a1e2c0098309096639b44c28549103e0cec451855d9f9e171a2a0cef715b50e9e63889b30b8e1504248830908c60cec70941d395b63bdc56d82e50866220c56e8399133a024c4318ba1179e0e9c20381d30b9a347470582910506153e17c900a83a7220c56e839915b60b942198093074e101c5e78ba110ba26741078fb506120c4c4a4890b0cd6022c0e943a788d22104233884320960e9c33a44eb90fe2b6a211c211151d0ba6257820b874a414c40541ab88862f52015c65b0356082c570802b158a395448080a705232b144ce82390126138a015cef70055082e43f802b80562b842bf8adb03562b1435f854f05222b5c43c8adf112e2a8c7528adf11062b744ce8ad90ede082c2758b670aba3caa148c6bf052200ac570857f04b219fc56d81ab158a196c43c8adf112e2a8c1c480f50dda175c158881d05d22b62187c87915bd0a4656d8a8f0522084456f4291805608ae43c8ae0805700ac56b865b19422b6a015c6bf052200ac56f822b15b50a464418add07320eac1d18a8f14c244c453c422b83562b142a7865b1d42129414886f9104a08c41288a7914c20864136402b90ba2b6c0d58ac50cb6367c63c88bf10ca24044308f8f15462b6422187ab06b60e9456b88e70d7e153c3cd82ab11062b6c0d5899d00561a542bd91ef04561d8412886fb0ed6298439f84df061d00ae1ef883b133a358c84283ef06be108c420884314f205f4015870703b906ae35f854f0cb600dc33d8ae103562b6c6cf8c7915463a9456c41ab8cf62b8432d81ab05232e8454741ab835600dc35f829111062b748ad838914c209642b442918356153c2f086bc8357) (ReplayFast.packedGroup 6 0x59600781648943003c3b84493801e1fba246c00f0d6d010600780408903003c3444457801e168a229c00f234d108e0078cb2880b003c82d43df801e4ada1e3c00f21cd0e6e00791fa86f7003c9324369801e488a1afc00f23350c1e0078c2885a7003c1e342b7801e29aa143c00f136109f6007889084f7003c57d426b801e2a6212dc00f160108fe007888c847b003c5834205801e2afa0f4c00f159d07460078606838f003c54141a7801e29420b1c00f15e503b6007873e819b003c587404384424ac200dc00f111a002e3a0887f10ee010c00d80a310ba142c0058369002603b40668aea81db00a463d8998819b2b1c57186ff0d5a210c63d881f07ee1024203849109320c245c888d9125e146404dc6130c3206dc840407b8dc621ca02bc4b5040a4a6200dc7cb050e0c1c43b887f00ae006c58d829280af2d8c371803310e63f2432d81570925006e3e5887f050e0c1c00d807b0b9e002c43b86510d1a21cc5b18a2d0ec61d8405783dd0a3e008c03e81e901da069a00dc3070136006c03d825f008621dc43f800b00261fcc066800f1e3a2a44571800b00261a6442e8741038e210c31d8639134229ec3c58e6d066a015c18e896702c5071e005801310ba1d042028409080e26247a487890dfe015c18e896702c60cfc34288a10b69058e37f881f047e16dc11e8d351b1215b43e240cd95ea2a6c54286ad066a2e0204dc07b0f964054211852680f71f2c03d809b1d4a0c1a04dc07b050e475203dc00f00861f2c29388730136033401981cf00f613ec39e407b8f96026c143800b02c6427403d85470f9d058e3e582870ec103360078043050e1f2c26385790ae61cf43b2881705a625f204dc7cb0a4e21cc04d83070dc60a1c3e58761054615c44be409b8f96010c143887710fe002c407809b145a0ada04dc00f0e7a149c4398425001613ec2f1809b01ea17d40f4803306d219442c28529023e4b4c0668453038e058c57a8a6d03ae2a6a0b1c5290a3e058a0e3c00f0a52147c583816390860fbc0b14043850e1f2c0058307145a01d40e38b630a4e44bc021901507360b120e3c1c710ee21fc12d8aea838f003c143830700ea1f2c516816b10ee21fc00584a111ee1c9c6d28851098a1b8c240909d071e21cc26a8b730a8e13340e881c704fa09ec135860301d634f212dc87f050e1f2c1838a2d015e01d40b58877001603c43948ee3058a096c5f383ef06d2210a078c0f10ddd0c1e43b887f00160ade1b489f4852f149c8128872851f21dc1ef4287801621fc3b5887715d60da441f404380862ffc019427f95ea365c54d42058a0a1f120e4c6b10d6622720bcc00f220a05e454c4163834e13d205ec5c300521872011cb63145a0ac401985270045028e0078ae8804714a42bc840d0bd5006e007887f15d100660078827001e002c22480190146006c1bd8bc7017a477c1d983b106be10745f38971039245340198d050b0209fc44985ed0246008c5358b010b4627f2011c023107d028e00c84490016028c3768307178e058c01d83b306be25c20b1c00f0016006422480a30dda0c2c80a90c1017b002c43f8369017900ee0078826803311241c4801908ae09641478157007621fc3e890150cb6124a01dc00f003211241c482510016477c4168163202a1e8469c883f0076348c4274163803211241c4825908ae058a0e6c00f1125058e8b1857f0a4e1a0420e4019801e11241c183890462002c0b182051a7609241f6801906be073414b901510fe1e84259896482c7003c1438d0508920e0c1c48231051e09740b183b123be0a5c20e87a1091a47d41f791111e4a45f414c875115dd0a1e007844907060e2418383e506be209a05ec3f915d5006e147801b0179058e224838307620e2412484eb04f6410443f84e122c6149c0b182b7050d13ae7a08d5b23e5138643f844907060ec41c48251202a11cc030869888e711cc57a44cda1aa205a259cd0521ca1b7c57142b78aea205a011c03b0046213a00dc28f056e01dc00d44938016004c1b48ef8891b003c3d08b0708920e241188df70fae1f946058af480330f9400c83ec88e7003c3d08b0718360e22057c763015e1d8220ec00f083a21ca22fc00f083a45c2221c37d12d1108e15884451f6d0f7e43f8aea87b3170c2e280e1114509e61d1909e83cf222c007c2791b5a079c4108b31001d005600a8abc879b002c00943cb8e9a04b21dac18708da2f3c18c859c853b133414e439d8d0a0c72021c2b100ea010c1da437b840a0f2c69d436f9e020292197c6a91559023e0478b08861f35143b387630e8e15f412a430587463e22176c7a925c50b9671288a485233b7c2df42898dfe1ab41d190df0576086c19d885f0da211942398bf082e309040fb80091881043612f870d078e398c631410981c6042206fc40301be43440864149823237c42f584d10c9e37a41c4845702920dec0b88db083d702fc0f5428391a20e9475382f906e508ae5e7833d0112001426042118d6212fa107c22d00420464346884c83ff1c7c13941ab90323de20cbc31d1146233407340958676118a043cbdd0ebd01be1ad894e806b124c206402b89a603a200cc1970031004e56a80350356004c40480350026021c52381ab012a29e40378aa3005620c42f880808027025453c8013151e220c56e83a3035621e456f8405066a))))) (q (q (q (ReplayFast.packedGroup 6 0x18922a2cb3b0436084c20a441b87922c1420d85ab104a2a0457c80158d5e005220dc3c91076209454083a3157a2be44d68481092e1abc3f4898518a2201400a841b10b5060e63c8fd5037a1e940c1435f8d0a0fa2013c3c9107620943e2819f07461f2c0138b890b56005440d8e190152197c25180a5060a384c18940158f0a207c00a8c7306a239ca013c481033e0e8c013881b0d5e4aec55d8af9044607d20c1c8bf04461dcc0c140278f0a00546398497004e0b3c1af837b0b5215140b0885a8f0b1204367821b0426174c20a8c2d1575105663c8fd50f4a10540de87848f9741a48ed47c584f6081464a825a88472a9c93c8c911b3e055c211409586720252337c4291dd501be037866e8de33c641484477800e11dc37847b582de0f9a273c717156d139627384e51b05148e29187608f53149400986f38de605d41ae4261876e09823c4c115016d1e1e22381d48f0b0a745bc477595da10b4552477183e616223b7c46708d22bb44328863179e409c177882881f303e42ea4767960a10b45554765a6222c12386c46708d2076438644aba1f62b0c56984ab0cba354a3accb05178a2b323a2ca550e8a2a723a3c71715851d165588c5915a51776576812f0bb91cfe39f8acb159a3d2c550473f8cbe2f146cf927319c62aaa39ecbc5158d1cc686b8af68e570eb45244725875a290a391c3ab14dd1c7e08d89ba8e1f1ab43d68b9a80db06f4036470d83b618121f1c42f07c51c2629586248e0f0abc13d81a10409145e3aa87510f76145a37ec5250ecd1bce0b786ed1b4e05da376c52d0ec103462f880d08497092c45346958be200dc34a89208dcb1ecc4d546bd8fba1af2361c6c30ec11b7e3b082a30d87149403e40d1806e034233cc6cd0daa1acc1668588877f19e41df46bf820e041425046bd8a561d8235bc0f105b2195c31246a98cae1a66295861d0c491a562f886a08d1b05bc00946898c061892343d1c51a1e0e0a341ccd7065d1a060bb86288cef00cc2848e868ceb3dac43a4673814e13e2338c71b1d19195e2ff860700f917860ba83e68a970f1c43144238cb618a2157c0a30846221415742eb870e18a42a582ea85af178416b8c12853b0bcc14e45f78a6617dc704465190263dc201acdf10bca35dc01a45f7853243cc1f245798a221892293c82509c1135e1fd89150d5e2db4620800908ee319c3728703130511ce0a4811925120af2227cc8d088a0964169838087431cb4431437781c60e847098c9900220c2436585490b8d0b5e15e87d520d9091e04784eb19ad080e8988be30e5209448e58121048e080c8a1811e857b18ac2fb8032853720940e3425d85ae424412e882523be050433d81cc84bb0b5c04f9091104a0a6c29383cd04ba405484a8f9e84bb149c41291df039a1f843f1886d207e04841c183b104ba007426b429b8a4e027c16b83cd23be08f45818af5057a1ab43c187810fc240540e68aaf0b5609d4529829b158211ec40f8c73232222bc1a285890e1e00c216bc00b00c20a3a15ec527004200cc439812108e50abe13d876d04b502e63b68aca813f4244412809f23be21fc0308aea813f1dac84883cd0fb61d8c05c82590282113c74382b1055e452432d809f10f212944f49095052f3a8456840b98172002c41281cc81731dac3ed876302d6002c1e6885d10f2459c2bf845f006640542bc8529164e42944d386f901720af416b8377052e142c1b280d5023a42545ab85c7115e18dc2d1464f80c23e322ebc85308bd040e2d888eb11de0e9427b85d71b76040a325c1eb08c5192631a8cb4826b1c9c09a464784ae04d2322c5611f361c24414453f8ffa14fc400402b8e5209440154643853600ca186cb8b061a08b20f1c1e30c0e1aaa002c6e10a0a260c0028880839320640e44201867a0802035c02900d5017e031805e83671c0c0d941df8e82077a04dc81d013518b640d8656890b16ac24246098af647da057ca2d015d03be1d980ee8a5f182429740138c5a004a312c625002518a631480128c774a94009417782ee004a0b6c16d002518e632580128c431884009416982d2004a0b7c16f002505d60ba80128c5f1924009462b8d0e004a311c6770025187633980128c3319c400946078c8e004a301c645002517fe32180128a5714ac00945f78d06004a296c52d0025149629280128bc30074268862a8393206c0e44393804a1f4a1b5c6350bfd080640e820080bf017c1b541b3801206ca09ec3930279123e76d848e865300a419445db8746244a2e9d00d04b516de621823c875f1c8c1d745a78dfe2e0a16dc02505b50b761d982dc872f0e5c4cb45a38052228a2c4c027114109963938264827f1cbc09f41958762065210fc21f12d90d0e2f8834283870c7c0e1429b8bda0a6a290c52104b5010600580408b033a240e3457d92ee058a2bdcd49047915d67d8827a8ae74b240474571a20609ea2b6cb4d047915a66d7808e8a63013c2fd81530a61156628489868a63094402785308a8f0e8c53d4261809e1cbc13045318e5e2ed413088330a610e1e3178012849309241c34541888e0e0a28fd1ed00250986128855904c2408c69244fb872a00dc1268119076e0e1227ac7050dbd07de0fb8902821b2c0c6508af4801f003c08644eb801e3972270c00f1e391356007882c899b003c4a544b3801e250a092c00f0249) (q (ReplayFast.packedGroup 6 0x39ca235c7410f2a2d441f3815700f211c430d4347951a2a2c4c690a1051b125c73991911cbe04b4344423982da18a2000c00110c508de44a86050f0608462cb88008113180c024869d083501263ef87dd004b00cc0ba862880030dec00a82370b9a1eac3d08481004a06a418c85d30c32180c0c186290e1214940ab85a50066409c000839503ca1aac0448049104a09e2024c46d13020122044cab9153e3a1c64885df104a215c94440498f621eac02440018f42174c6c681bb0a4e000454f8de11515000681385cd0f621eac000846d0093000c49389250091000e3fc87f709d2084461640018b9a000c4c6800101122642024c8a90472125c3fc87f7064613c46168f5b0092036428e40258f661ec41ad88e7074a1b942e687ab0f4212041a3846b051a0eac1d683a31172009439284fb14b90a361d285cd051a265454f87cb917206162d587130aee22642348637030a1712235c35b11ce0e943e583ab075a0e8c29988650cb6009455c81490e4900962d584970e7239cc8c88025025a0774302867908d51f2e1be893f074a17341468995157214cc2d588650cb6052452187130e1a1f140c7866c8f8b04b425f47138b5637fa25fc58f0c0a200a1a3c7b10f660fa44948b99115a1b9446583a50b9a1eac3d08481068e12fc1d583ad07460e640248a8b092e22e42d584ed1d02039a25fc5cd09020a3454f8ab915160cf445c85ab06d90d1e29387b10f660fa45cc83a50dca17343d587a109020a3455c8a8b0d3a110c2d5836d066a3702146c497117216ac5c4873923220c4c0968c471c3508de00a837b09020a343d08237068e24045508d9f036e32445b84347863214ca11bc28d0f661ec43d587a10e8220ec37283e9122e22b44948347046e0eac1d683a300921c4c24b84f109da1fd42c68edb185a3d6c50686b10a3a036c3208bc5097d1c4e55c8a5d14ea0a7e8988be3039e02da11bc71311fe0e945e085a9178a3e6409687c5153e22bc44c806709320a7c2e382370d991f1648b88ed16b207d46168e1b0c821acc623858d0f0b331410e4347868e0e8c2998bc516e10d1e1a387138e262aca1a3cbc50a650a363a0828d068e1b0e361839900711b0e4808a8c8073347401c43478f661ec437283e917320d1c54f8ab315160cf462c83991a1a3dfc7cc82e10ef50d1e3618399151a2a244c683468d870e943898bc10d860d1c544428d8f421e1418c81a90d3a106c2c8861d083205bc14680328f0b1ecc3d887a10dca1e145598bc50d3a2ecc20d47858a4e0e9441d871317823e645e286c303ea2d7a389c497074a266445c85ab0e7246443028313059204b423387130cf11b0e5e085a91f3239cc09681eb0d13147461645918f2a1b0a299c69d0836188c30e8033056211143cd436d86da207c67f877b04be03b2221c6190837180c34485250a5a43cc03e868102de1b621bdc785107600543a0837b15561d9c55e8bcf19ae219420d85cd0a66110c0d8857588d220947104533871e335a20dcabd179e335c24b88650e8220ec5668f9918f619a420d86ad033e0e3e17791330ae90dee00a837b084a10dc96684351abe0e3c55e84970a6616443dac861175e15ac27445918b9a0df449f8591105221822c8c4970b561ce42c884e9094a40e4326ca4f104a3cf4540453390762b348df8fe118f62cb48c8835b128a190429990f30f6a01f21c7c4251abe193441d87a110be368c3d08abd0e82125c4ac8091033e256c35690d7191e31cc3b582cf159a1e3439c86190dda1a021bdc01506f61e141c788628f0b0e8c2bac82515010e3e55e89590f421d0441d85750b9a174c22187a105ce1f0417782f9006e2bc4233814907de293c1d78a6904a21d7c8a1803304aa111c159838e8aeb2af424b874110762b343ac8f9918f6180c20d86ad10ca2bc432d86890a5a3b8c637868086f7148454b874110760dec43185cd157a1d0441d87a10aea174c4ac84428ba706a418c86190c06060c31487090a4a05bc0198795254e01f22bacabd05de35640c3881b103a106c5ac4443892e02440cf895b21ae0aec3c6873911710dee55e8497159a46fc7f08f9918f6106c40d86ad06f6218a20dc481157a26b463985d31ea2311c43d437b8d4e35640cf422b90360cd419f8f511179067e22187c2802b00540cf8aff15762be455492730ea609ec45f89a9092e0d1c115841b14ce0eac191823906f5106e565849704f6218c3d089a904a21bd42b8837b204e11b43fc87f709d230b4252923c86f72f3c45f88b907f616ac39c9191113108ae5e78863135215d454a8de1067a110411588b907f603dc2d5851d103d0d1e24b8bcf117e1c742d489012322171c04883fb074a04b44828e1b185a3bd411bc81b1d261472006c3991a1a0cf41918f3113c208dc236858b0aee00341fd41ad8cc206b464142c18c6e19b20cfc015033e0b0464a87e6833f120400a883b160a26b455e8aab0ece219424b86af0ba6314466b87790f7a067c1a385ab09f2464418443478b9a335c45c81b719222094728419f935a1cfc8df837b2322216a00ac0150f89060e30c8688802b005420d8abb0e3a2bfc4d4883b104a29fc11185db03ea1ce418c90fb1335009e2c78f30802b1f2c412841b0792009c2d58183002a29d20c1c4810e72067c5c48c790cc6060a013c41b0f4a009c30c8603068e) (ReplayFast.packedGroup 6 0x71c2d5808f050e09ac270833500921b345d085c30f061e0433286630c6e0ddc30280bb917e0ed2024c6b30d62007c5e788bf06320f0c40380bb0941007e5e788bf06321844586400d8002096c0478205002a07a40068425078e10b4197801f000601e459687a10ec23b8c02480f080f31e545a88d3107ce0f940b380790eb60ac401984cf0dde01261838d2501d90036000820503d2096c047800d003f058c3d58fa6801b00040f4808f178a000400a808f04b6120422b81e9001a0cbc41281c706d233cc00f87810f0607a40e385a9050e20ec2e380e510b6170a00fc6cd011e07a400681c703d2023c5df81a7003e09441db8bb50f120e0200fcf8f04d61ac4359832f120222fc1f486bf17321dec1ba400d978a000e30180488003000c00684f3000241a45828ac30e3a26e400f83530e2616ac7399191104a2a1c08d82c901ba1d345c0401f956210a42159069160a2b0c38e89b90a16464406f871306f60b2425583a4801b00040018ab120d22c14561871d001a2bdc39886ad18e604045f8801f095207bc4dc882510ea2a1c111812c82031fdc0fa40fb8d5a3e9c2578294801b00040018ab120d22c14561871d137200543a086d7051a04040068a9d06a61c4c2d59191104a2a1c08d913307e2227c164831b1fba0f4a006c71d13720e6419e8d0d01f61c4c2d5800d1ce64644457881f03d61ac43a682a1025a3e4207dc399144203d4686833d1372180c30c86290bd617940ab84a50be20f541ed84e9211229542bb82f10b1603ec1fd4101802a0004001828d156241a45828ac313721d044ac8101153a0d4c38985ab23222094543913302b618121a9cab10c3220941ca8a8702360fc4931410192b21e8436b8399067a34345108d5904621f1c45286f912c20404252851d05290a365589069160a26e4285919101be1c4c1bd913302b612ac30241f5a2660dea06fcb0515861c744dc883b03ea0dea02cc399067a356435388a4800700048348b0515860054001828d0dae016421280df01121c4c2d58353104a0b8c543879b1e7a0ac41dd8a5486a71c748c88e730b9a26e454e8825073210bc2188a87066a0b2479e80dd11a223cc3a6810b18e60dc40f782190485037e02c906915861c744dc850b15a60afc5ac919103a618c40248713104a2a1c2b985db177e0b2406e84ab06621d3430288e718e607741a9846e80b341a456180df00b10a365828ac30e3a26e457b87310d5a2fc400f87830f0231cc254841b061207bc2a48e7305b60dea06fc71d1372022438985ab1ce6464406f8825150e0b2479e80dd0e9a295463984fb1e6d037e38e91911ce617344dc8a9d073207ac4128a8707860cd41648f3d11a21d340858c7306a60e32044c61901110166001906915861c744dc850b15a60afc5ac91911f4e18c457b80490e26209454385730bb62efc16480dd06621d344738c7306a611a40d681dc8093012406f4003a0d22b0c4dc874112b2000c21282fb00b20a3457b87310d5a1e0c3c08295094a106c18983e3153a40e46af8a55104a110c54385ab1e79106e111837b904a2a1a146c7a10e3a26e43a086d7083620943e38533150e257c38982230591016617d89b90a162b4c8c881d3114a0e9409690d680072b0c4ac90690e3a0a341bd800315ee1cc43d786ad0f061e043fb87f5052a13c4252903914aa0eb40c3846d03b20162001c5cd12b21e8438e89b90dae14cc38985ab1ce646444128a870ae60b2406e89250e9a000c639835308cd0dee8348ac315a60dec561850b20d20afc38e919115a625643d089b90e821b5c06f871308d6022c18d8825150e15cc2ed8bbf091211b2235c7c7114a25844af8e370cc2232c16492c2851b25641e489b910762a741cc828d08362bdc39886ad05761e043fb829508ce061c36d8e2d0e15106e54e83990f421c744dc87410dae1a744128443150e1c4c1118335059235644af87c6851b142c5698b5923220a341bdcaf70e6212bc3fa84e8851b0e644ac87a107921c744dc874110761b5c06f87130d2e181445284671ab20be419a822b205e1c2a06fc69d01121644311861d083205bc1f0803280030004216837b002a037c08e8425086e10d414684811abe2094221886108362e243318a7507d20df41d284710e260e8c49f84910f8a0254709441b9abe120420d42e38fbe1f7434380330efa0b4c0908c3681bf0004216811d002a0dec0008425086e10cc14687a10f621b9421a83a506b6235c1be893f10be173424082e3132a2a2c29988251d4a29d401b839514861c4c06f87c485c7245446d8435086e0e9421684250e82125c6af84430b562e243898e73232202ac096861b1c0630b2146c481086610d42168437084a0a341718aa1132211ac54f42e38b4a177c4ca8ab30b522cb4301804915721ab45c8929907d2209453a80951efd01263ef87dd05c601222efc49708e2218432d808912f211ac414870f159111ae24b85a908d516962ef8ab30b4a2a2a344c7570065177e6af841a8b4b2cb4299441b892e11c45dc841a88e316ac5c4871310c2464433183a50c0a04b43fe446b9f1e46441d28347825a2252171c62300650a363d087ab0f62217c37283a511b624541a382e31542264454f91bb05190b8e21287410a6611ac55980f98e260b8c07c8c8288d716ac6d1873908d61d84288861b0156))) (q (q (ReplayFast.packedGroup 6 0x10cc06e8ac9118e45f41298983043201ac73340dd8bb61c4436b80030b5643ec1fd837d07d224b425e810910361474709823301ba0c4c36286330b9104262d5881f012a124423e86d10c1a1d2207cc00109be2f045968003131616a438884a310c622fc2198091074a0fa447c8939068e01948c8858f09221fec79886c1103e02d404a8beb14f902d60fc8240809300bc00a8001104a0122042c37d08ee0212024c7b30f621eac0248ac9134a394c2be85a9120201e41d2809982c204b2024c7110f661ec43d587a107921d0426f80030b560c643728091122a23e4024899914ee0e8c78c809914be0864119851d0b6a119204cc25f09ba090c5868a8c80930c645e2865f086603e2017c015135a2b348df882515020e8c0178b2d1316000c0668af10d5a1b7467286f0805f2b340df89ad1e3224040178af10f821ab414883a506b60fa463b881f206a235c1d3833b021100be3a086d70006067c21a8758802b000400a8049013200bc0474099816a2bfc5828ab10eda1abc114809902362a1c2b983f123b62cec016835681330d245828aff0b9a137c8ed809910aa121c2c38d6f26621cbc5374229960a2bfc26f87a10d1e1e9c0b38a6f160a1c4457f86af0eda26e48ed8b3b0922126410682291989059e26581668453163c43a893882cf3504079c037165502d62f680b50df6033426a87110d42132c59588151556179c32d811f1a7e2a5a05ac4df01e6059c55492731b3e02d43a941678eda1e940b340f3955603cc66b4223949e087c53440f390d22aac6cf80b58cb62caa024c015000220ec412804915fe142c38f4049809200be0178682809302d42c080cd0e220e8c56680f3009102d605a8acb14fe2aa493983a307e2219432f84fd19ad02d680884df0eda02d20fec803198a0c8410e41f599ae2aaa0adc49111a9055e4768f991132019c24c8f9b0f0a1b5205cc7f119ae098452040b58f4a218462487fb0ac214ec2c7893909b61cfc4978534808b0e2c29083ad0a62293a00ac00109be00542e68045011e2bfc58287110eda1abc4128a871ede476c537849902021a3c57b87fb0dba1e4c05c409995ee2c143478aff0d5e1db404787111676476c26681ef00be4cc436e8793043a247c1bc4045800200544128045019a026415790eb074625e405a876d15de272466584a5152a017481c8a4c80bb1e043c1805d208e0dda05ac0cd10d2341457881570eca2ec4431898519ca097c1298437130502660008015104a01140668d050792137c0ad80b5038e09ec0b18963050e21a42e6886318f222fc21b882907d216ac04c40b5816a097c43480cd1a0a17340fa8aef14fe2cec8be821303261b344e487931996124425c824111f624b20fac0cd10d2059e43188bf086e1fec6248baf093225aa0adc3c910d20334682825b15f22a0457883a310c2261486b87e90ea21d3c67287fe808b17b41e484cb0202135405a82af21d6371c0ab876d14ce1e0c3c08323043209b41398231008a1be43d08f310b0e141c24386d112ea1acc35882da82af135457c8a690ef21abc10c898504661b442d180e5065102d626a845302ae09ec05a82b682af371c0ab8a7f14ce0a2c2ed8f6f043232c4248881b0d660b6c1ac41578f4a43843fe8321130a1052080c4cb0bda2cac40a872f0cfa00dc35085e71a824b4c08f830b11ca0fb205cc3790b1e24a449e40158002209400a80b902022bfc3b68b04817302e45664101904a20ec0008015055e43ac1d180f3178216a43b687830f02058425188bf1202324a079cbc10b522be43bc87771e3208a40b080df8612216c32f8672802b0f2426f80df1a0a033400a808f03d2071c13d85a904b600bc0b18963050e262c45f83e90133207c6c180178922025200ac0cd1a0a00544dc8aff160a142c569868f15ee2a1c2b991db22fa2cec10381ef0436064c0794015819a21a400a8acb159a2b2453b896302022f5443080990b56005a00ac01510d2341457c8af11502395c7bf85a710c20ce410d86691f560a747b840df8792037c13d808f04b600bc0f481c7016a0adc2d4808f04b63f544c583c704c2055c0d384911e79055e36b84df1faa22fc7c7842507d230dc49480f5128d040678c87e90829037e06f89b915fe2c142858ad3150e15cc357871123b62cec103821b04260bb4079c9bb01e3124419d80950b460fa40e98f9881bf037c5658acd1c3229dc388854481bf012426f80158e22037c2d487fd0ff6262c18d8f9b0029037e5e08e51074601e638885db0b521ecc3d8898512021b941f483a5074e039406e848e809326b457c845315021abc12f83a318ee3dfc54b833b04c2293c5df80e309220ca44d98095069a187c4868798802b081c4b5400d92721f12000c00104b6023c1028015090200340248425078e10dc2168435065e357c2218825038e01e40b187ab0d5a2fc45c084ad09520ce419d84a08093000412d808f00922f540b140898c06060c22186190c521c242968417055605d4019817707ca0c449464049801a000422b848104b6081436b8089065e20940e380df00920da206fc6030c3241143144049838e16ac02484fb1e7a069a044c0150dae003400084570902096c1028089104a012403cc0df00f20b8c03a8a2d015e00dc1f3814921e61064079852303f9037e22284050fba134c27f875e8093) (ReplayFast.packedGroup 6 0x42470983c3161a007c28e80f705c100be00a80030002209401780b90f421d2c17140b989963a1c079402f800200540018101104a132c0088049011222fc87d8319074a24e41fd88db0792173426f802f0f4221844318433019e263406e402f8df214343b190c50ed21dac0be85111db612fc2d584990c662542008c003002214841d183ab075a088c5404011960a000400a800300221d9c5e7802e809317b437d80cd09961a6a017caab0b9a1d046cf865b16562bc401790270ae900be35688630f8226b441d88b907f616ac48c88af103e0d14232849121ae412c00bc7130f19004600180150002022400b80110ab6198c430886517ee1e8421292cd15e238c40b3882505a61a1a00bc0cd02021352008c011002a000c04485ab0b9a000426f88610cb6199443190cd086a20941f48a81173224a45958af10d5a2fc4140881f06f22dbc05a40118006005400084df0f4200bc00885d300922bc43e083fb07d20e9447089290f42174c04485ab135a173438980b914d206cc00b91910c6e12442e280db08c5005e4d68017062604a44e881dd079d02e604485ab09f6005a044c4430f2e022200bc6ad135a2094326881f002e2a02024c001002a000c3d0802f0e821b5c4128167033e2a0453482191c4900be37d8be50199004654b92cd0f42000400185ed002a20ec2e9802f15e201240088a6880b311b41b184688093075c11d80f517da2164252865b0bd100be00a87410dae20940cf813d1501004654b92cd079226b412f810115e21f0435682bb07f6024448d890f064a119c0c3840f1c5a0cd438a881e800700bc0088003005e023c582871115a6142c00a80010092016404682070a261e0c3c080f50172057c7988a6f02ae2bdc3568b9082bf157c2b08ea082af023c58289b904c22f8c52a805d150d02e655889b909e62a747cc833d03923dfa02cc015005e000c0248ab1011e2c1456989b90002137c02c81a908563e640ab8a6f018a2bdc35680b882af1c4469183230519016604787111372137c02c804d846e1e0444a4049960a2b4c2858741000206fc026804881f30fd47cb846e81e30e94145806700190136558804d15ee1ab456980b9904a046c7bf40599c2a0dea026c7a109ba29bc4f2837a80932ac404789b909e62a747cc833d00b21a9c6ac82bb0515000e0178003002320942b94003805e2c14569850b002a00040248011153a000c57b84cd011e1c44569805f0d5a142c5c889b909be209454380f10636263c20182108007023c58287111372000426f800301721c4c02682370ab6197410385131d421dac07a855f00ea3cc40198a6f088e30da026c1a900f203149864011800200540178b0500922b4c285804d0792023c58287111372000426f80030d2e1c4c05c82370cba081c2898ea10f0604b40828565096220940e488d908422a1c0af82130022166c30a40b9800618dc638882501ca2a1a024cad30a1606fc0248a9d01722bdc1bd87af0d5a023c3888ad30a1606fc2ed80f195a6142c4dc8f7f1e3203c47e782be81731e841e4808f0e2226e43a0883b0dae000c26e871314de0c8c03c88a505f60be47128f991bd640bc10c870a80f3074c0d6846c8093023c4dc8049009b2bdc3568c7706f501261e4874110761b5c00186970e26229418d842f05f2356423381871c5a206c3858045859a12da017c02f008a0cbc66b804503d200bc12d87ab02c61e84000804901f20a6a024c25b0f661ec43d587a10b5201240b1800109ba20941b4404984d6049419788af103e432c35886be808b00bc00a8001008a1d0402480cd03ea013426f8bc119ae2404596886110c622fc7c785a9154e10cc1fd8091074a1ab411488ed11f224e427a881f0486009e05a8065004d0126024804d99ae2a82024c4df19ae240443088631556264433384350e220e944548939068e01942c78f311002296c02684611c9e02e2022c02f002a000402280cd21fe2f043a084df1202195432f866700921eac03c88250af901e637288ed0cce1ecc1d2885f1f3204b403c8242809316a45558af1115e1f0435683fb103e24541a285bf08ca124423e816121ad01163d0802f00020114566804907560e6452f84dd15190126550842d0f661ec44cc87a1009202663e586e480932a8421686c3204e13743054045802a1b5c3d087410002240402484d50e22011426e8aab0ece2a5c3d1833d1f0901265e08901002a01243d887b3074a055c1d185a9013201e20abc00102ae209413c84e104c2371a121c3a5127204b425f84990c8a090c36a4157802a01242d489010f661ec41d286e517822094539842d115e055c7cc812c84871b3435981fc8093240436b874115561d9c1c787a2805f00bc0f48049104a090a146c7830421090e0e3825b002a2cb400180cd0e820a1c59680030486058a108c53f04210a2e1fd83a5062604b424c8c4e8487262c59688bf1f1e08a61fd891507d21ab42d48f19103e0a4404a849108fa1b340b0c5390a35012601781e904b6005400087a10f561ec43d981630092000a07cc39b073e137415b40a58f661ec437283a511b6003424c86330a6e02ac2e440498cbe058c2d48319178a02941e3882509ba071c26a82b704320e7c1438f19046614742da84a0805f2094024802f002a000426f80f914ee0e8c4cc871110c2218c45f8985086e)) (q (ReplayFast.packedGroup 6 0x1bcc03a8a2d0dbe43cc1f38bd10c721a02093c1b3041a31ca08dc81d1fc61a1204ac5ab0129003e000800f014503ce21a8f7081cf068415b400f801e0004576409981321fa435789850a92207c19d85a30b8e0d448d040e58b5e16b41848031124a15245c281b281571c2c195915c814b1abc3bc80e6812b17140558ef8801f0394000800f15ca00046998ae3000221843dd80a709f21abc5d087a113422a4404a811b104a029453d40e58002003c07292da81cf085c36740e5801e21840008109001e067457286af0f421eec3de809510ca10943ba842d104a0394239844f057902560009219158e0d9c084881f120221946418ea1084a03d406184a5070622041818129104a0b4a007c001012a198c32f866515ca2b1c2d580e715c604bc37f85dd1762377c8e08f7119ca08c40fc842513060e24412800e81cf0254000865f158e2b9432d810901ce2ec45488cd7104a0392073c5ab0d5e197c56386650cc6196c3f987a110be1ef4396837d07d2232449c892d01e62a4462f80e681e7046c07983ab0e561bd4531411b8e32139c5318251223503ce38985ab0d5e268403c8b7d154a0c240a486370cda2922073c6d713420e642d586af103e0c9c80d86850922145423e84bd0e2e1ce463980e723222df47b2858881cb2a94071c14902ca113c09085090066392c26981d10bc502666288098812b000457280950b9a038c57186ff1ee210dc21a88290ad6319a071c09500022b94412854714f6038c5528775004e335a071c5470b9a196c0718863084a10dc21a843310522a442ad8baf0ad6052434384e901e60b4a071c5cd0cb61eec3de8829036206ec1e8814914922d9409b409580022b940008ac70d5e025441291771efd02560008ac70cd2199c90c86af134220ec07188250a8e29ec7bf833910c6109421a85f706b60fa41d28945012a0e9c24880e50c8231ea071c001158e19a433392190d5e26843de872d10be0fa447088250a8e29ec7bf8339074e3e64071834f0d910426000827c81f310dc21a828a81ef1bec5f484d481e7454c55b4001910a000206ec0c30ba9036e1f483fb1e321bfc1828289077211dc04a40d78376082a067c4910b46118c3cf863709ee3be2007c119001d030637f8ac8814b022438980998fd20c22044c5ab0c6e475a042c6ff18cd01e62d583190e2601ae4578bcf10c61abc3de872d103e0fa41fd834508c615dc24884672322360c165830880cf125c7b24065863201267c287a2805f05d43118628804f0fc427e401f8c320e5200ac7af171a1c1419180f900f20e944708939002a019c1f984bf08de0b3c0ee8273075204c436d9034802b0c2400881730b7500467cd8596800716ac32f8ca11d42128c4808865117e0212000c01104b6023c00080150006007c03281630f561a0c032816304b6012404485ab104a071c6e686ad0672009c0358ca6804f0d9c5f5833906323c0445f8982803f004413583c704b6023c000800310c6023c3d087ab02c6209472181c704622c32008c0110006007c412827909f6371a00fc5270023000400a8003009200442f684df003e009c04c806515ee00bc2668bf1094a029405cc6190bc50296118805f17e21ab455889b90b5622bc40f811b068a2e2c52a83d90c6e0d2c1918f310abe0842017c02700020054001809900ca2bdc00f8011009217b426f87a1014a16ac3d786ad156226e42e680c1115e207c5438345005e06a405c8a55045a0c3422c40b98856076438982bb08da11a43fb832307ea16245c140a58c0618640c1812b0e121794296884b023d019605c80a500c9026600f80271562000400a8003009217b454e833d1442343407a82310132033c57b86ad17e212942f48b810c31033e0938e43014b1f7c01b40998002000c00f802715622a746868231144217b43d08e4315ee1ab407a8ab1067a207c2d5805d8c321792013c01f00020054001801100ba17b40138cd710c2196c0c58065817208d4093402780921e843d587b101722a9c4bc927900ca0c6401340658c06108c4128e5280bb13cc6c687f10cb62f540248bcf117e17345958aa712f22a4c19e84410131009e0c286e4803f000400a800300920044044801f137216ac0138af70d5a01940678bf1094a2094543903914aa017461780a50e261e4c3fd87fd0c6e434422e81ec819f2bdc044804909be209454380c18f5e1ab42d589b90b9a207c4c2833b005e029452a84fb14de0c8c06b834f035d02962d5805d185e18dc1424065803e0054001802715ee2a7404486ad0b56207c19a837a805f1eb42d583d700de03c423286370922185c0c085c8804f007c4dc8001002a000c0248011099620940808a8714de086413682310df21e840608c7d087e017452a401f802a000c0448001009200443a084df005e007c1b38979117e43ec18c83a512720fa45cc83fb09be019443088250b560294356802717d502962d5865b1252173425e80ce80cb25e487d88bf06320fa449483fb122a0f242e684df0f5612f42d580db014a019431b86170c26060428c84910b91036e2d589790cb62094067ca7d0212147411983950d8a3cf4525401f8b9a21644bc88bf21f60c641d2893907d22e6400f886308664af43568beb0b56009e0788027103d007e4bc90fb117e0c641f4892907f61eac42f84bd1526209453e8335130a) (ReplayFast.packedGroup 6 0x2ef43b580610efe18c431a8b05003e060c1ac40e581ca0ee64d28aa724f20dbe1fb8bbd016218f41fe8d9f19ae05544bf846681cb07d42e686ad0dfe3ef44bc904f04a603940f683b900c20f0c32a83f706dd0f0e0f68fbd07721dac0e98c8906b1074e2f6812b017201741ae84c709864a3408f40e586921ab437f8253209e309c4bc8fbd03ea0d9c2e6834d03a6204c049801f10ca22e418e832b01ca29040ec81bb1252207c09b8127017e22ea1ddc6ad0dfe417c1dcc6ff0d5a309c42090d707fe124418483910ce907d611981f521ca25e45718aed0b9a2a940f6877507ee1dba0fac25f15c61bfc2cf877f15c625e40fa8aec876f1bfc57b434d869a2a9c4c88ab10fe607d21a4c349007505260a48473088a0af21d4c3cd03cd0cee752833a874f186428f43a3887a41421cfd02714110e6e2fc836a872b0aac32b438f805e1a64019438d8cd210f4432438384460bec5e243818a1244721bdc1210a810de60e983fb0a8614e446d895086ef196c424424f849e41f21bac5f10d361a4402e4371907e1d3c318857886df055441443698eae00cc31181e1022a1e1a1b1c63106b3186434c8625016614b42f5812123fa047a1abc235044e088c14d8cad04d9071601984cf03890d4e01781850d321a221a8c6230ced0d3e00581cc852f1cb46b583a48003000414b410d800204321a6c0012155006e000801a868f00046cd427f800209fa091c0010245006600080188677000420e43398002117a19ac00124d506d600081b4865300045ab41df8002077a192c00108f10c6e0009302862300042e5430b800220da183c00109250c16000858285f7000426c42f780021232179c00109090bc6000847a85d7000492642e38002140a0a1c00102850b860008e8a85b700045f742d780023d12169c0010b6d0b3e00087328597000469c42c9800215ea15fc0011cb50a9e00090a8854300047e3429d8002140214dc00123fd0a56000927085230004915428d80021822144c00123bd0a16000927484fb00042b6427980021a4a139c0011369079e00081e684db000457e423f800208fa133c001153508f6000823c839b00040e642438002294a11bc001160508d60008af484670004575422980022c2a113c0011581088e0008ad08437000432c421980021e7210ac00114d9084e0008aae84231e2c29e420b857a07f6295838683eb1bfc2538fbd0d5a309c0fa9027086e02c4133805883eb1bfc3568253094e15bc0488409121e3fa442141ed83da0ffc82e41ed87fa1bfc35682531f7a22d4277905083cb18647c1862483a70694832830883a320741a280970b7e0df41fd8d55126e1a9423240c580021cbc062844d0bad072600087f315fa182423c84db18f23f5417985670a6a06f44b741c78d7a24ca0cfc02f0ab1029e2d8865f165a2f2c04b80a7033d06e618c81b8837f000418c89b510f60c240dcc72d0ca613e2024c439088201220d9c29904a906c63e481af8b421c9c15341ad87f61b945d78e96833b319c6318f7105ee16fa0c5c66910ca06e468f418582de32ac37941838c3217b42d086ab03ca18a20c0c6d121ae0b3c3b8417d8f921ca44298cdf0d29059e04b84e28077000401d41658c4a14b434041618c322caa0afc4a3116105763dd886081ef0ad439384cb044e0b5c636862b0c760baa04cc20702c21ff2012c2bd0e120092044c72f17c901966168a9e805b1474366402380461d8a000c001005a028a000c02d104a151c04c800121220f3403280cd0b56022204cc00102be2094016887702ca151c84880990fb603dc84883cd0a8e022657385db0112057478c881f0676168c2ae4099879a2b9c388808917120264572416590ba2024285415f904a00b400083cd0b5642441e6854702bd05866ac88a482bf0574951881e82bb206c38983051e321ac416d81ab06b100767599169003a14ba010c67f0afe008489240158d5a1c440ab8c4f0da21e0c0088589002a3cc20abc4910b46108419083f3035e0032084c5f307d1038e80d85a281b71c442d58697040e2254302880301b6229407d80f081b70e642178d59103607b2032c877000100b643c8000804f0cf433789e107aa0574150400f9272163c0fe40018002028c0008aed001e20ec0008109004e019441289a114f60c642d58f190112036c70f85c50b86168c0168491060a227c231917711ba038c04a40db94f6036c2168c910c1e367a06dc5470e2629ec04485ab063226841b387f3154a038c053886502ae2b8c780836f0626036c10d89b30b821a2a0abc861014e1d043f986d7033e128c4ac8ac71eee2ada071c71314f602242d58f190632268432d86630cbe2b1c0718ae319ca06941fd82890611042e46b810a80cb009c084800f0002209457684e10e821fcc5488a7b0b560cd4219881f0d5a0192097cd9f011d009e01380010145009e0008aed0212003c097802702ae10b408e4027825e0004084800f02ae2a944328cd7104a151c0138a7a82af1e3c37981570c5e1ea20abc75721e60f9c1f58447055600cc03e852b0c721a32097c001025e2bb209ec58910f6169a098c6ad0a9220bc4aa88110b4d04be0978001104a2a445718a7b0d5a10cc672821518ee22e2097c001104a0424007878f0f921d8c14c812f09e63dcc5528b9714f504be00781090f1e1f243b085250dda)))) (q (q (ReplayFast.packedGroup 6 0x81c035806d042a0b2c6f583230e420fd41f9846d0b1a0cc4034832b11ce25a447c80790f8e1394122407981160be41d781dc80db00ec1e685b104a244c45f1845101ea44541e0406b869200ec00882270e2e027c4048223079a16c40298237040e0d9c42e86d7084a01b48988215059610a41918721114a0fa427291a280a70d240088227013e002c1708c2c80230d2401d809f10ba09cc36b84df027e085413e880904460a3c11b82cb064633142b1805308ce061c1f9801080a7158c215842906fa229449f8f1b189101260f387f3007208a41098273002a1b5c14281c3044e1c5c66b8d9f0f420bc40298739074616ac03c8b59232201243d1860f04ce0be417782f5130e119c1ed82151472206c0df8c2c80a7005401c821304521fcc36b805304ce0cf402482ad0139014e00a8039042608a414281c3044e1c5c1198d9f19ae1fcc139805304460bac4808e7301aa01ac01d80390452088c480821319ae089c14280150dae1d040b687a3042a0c5c7128eb708ce082402383ef04860ecc1b2405380761e8411385cd003e090c029820f042a1ca41d8830322622f8c1278195039e44ba107c04725223adc45c41c3807208a41428213002a083c1198bc50446070c595865b1a7d083e01c8229050a1fcc10980150dae083c0b082eb0432099c19e89bb009108660b08223120209cc09a803f04fa01ae13682e112f601aa107c0390465059e2d48166808316e40184039808200e4032c061108234441fb86af00c907de38b8d9483db41a46ca41af912e06ba020c041007242540d7c6e9153d010602083a882db0a7c01d4041835e07b400a804100721f243b087631dc605b428686f882db00543e481ed00721d8477185250ec61af40ea8677023a05a4311816c83db0474984801503aa047430c87c90d7a1d843b1852502d205b6644862882d31bb40b4807d254e0aa431d803282d31bb40b4928d02d907561e6823e82b300ec1168b8b04ae2f840759242808300543e483cd00721ad4394804108aa020c11f8d8d0cb61ada0a3c7c90e521ada041c7290f921bbc4238c8d19be44bc15e90310c7617940ea80d30c52051c34f808280930cf402440cb9cc20f3201cc159079a00e44cf401d8fb60f3426588090112390c06581cd0a1a19ec3b191710a9a00720acc1e70073056443f8039035f1dac0d74039802a00e40ac81b103a301840d7cf8d023900e60ac80150e4e07443b58039035e064601d85a10bf60ef402782250a1e155410c4039807607443b5819109e605643f980150dae1d047bb8041195635a442087f105c6127c17c80390f4507460ac801503da01840a681af908234448e48635002a06440ac8161035e1d120a6c03b0b421c9c2fd83bd009e051483c8265098a0744075814c83db05642d080150e4e102c19687c90ec631fc77f41d18a1244340194191802a056418f819100c221046888427035f2e947c68aa11202068e72a815e832304d43e4803f0c6a20fc3b581ae807f1c9c77f8257070237f4262803f026a188c31d81b10c52034c0d18caa826b00ec12883b10269056e0308e6082b308fc07bc00b0939005e7bb80f6802b056c0f68235046e005c111801501f6089a00ac1ed002e00520abc4b50b7e0b0c37b401783da056c109801702ae07dc11b415783da0744121815b046e084c00b83cd09be05641a483cd0b5608d4382827304fe1ab438988af04ba207c86b8793068a055a0acc1590c6e0fd40c841d182b607b411b82350e0a084c00b83cd03a2088c2d8820f044e333407a803b079a088c2d8823504fe0b6c1d98baa841f07b40e880158446056c00b8235042608dc13983cd09be0d245c685b10d5a02a44578f7f068a005403183f5232219bc06741d182b6005c0f68213046e07440fbc349079a16ac11a82f104fe097462741d1802e07b411a8213079a0744133833d0fb107d684a8aaa83db056c00b899f0799074e4d6889a833b2a9444b8ae682b706740ad41d1841e00ea0adc15b0465067643f801682b7005c0aac00b10fe127209dc33317c102c630c85cd0fe236345e787a10f821bb43b187611052149429581a9006643e41528657047201f202bc0eb02a1005e00b805704e608d4109822904461ab417580e480af005c0588af713722b4c55886ad0dfe0fdc5de8f51112e3e3462a8c270a1622bc31f8b9104220c244b0805710e902c61dc80170d5a1bfc4bc8c27209e02c455091bb0126059a058c1ed02760e342b7842d016104ee1fb842d02aa22e2072c81f115e1bfc356923f068a025c4bd843b033a056c0e84017802e0394279813b15ee2ac454e86ad0dfe0fdc19e90010162406c6138c5507a60f540fb8dc28277005c07284f30276074c4d2836e83a7005c072813b09e61bfc4bc836e827713cc553899115121bfc1a68ca503ae02c47df856e81cb005c2e68235042608a413386ad067a207c2d5809d88720cf469f8f85179e1104414401781ca08d437f86ad0452084c13981f50876094c142829d19ae0a6c00b90d709220bc409885ab07460272098c01f03a6060c3038caa802f08d437f8cd705363dc45ea8d9f0d5a094c21d904b026206944aa801682630d2411a86ff20961dac13985cd003e20a40e98359048607640db81bb044e18c409d82cf16b2011c40e813103e20f6a072c1f501ca2bdc4dc8ab10776) (q (ReplayFast.packedGroup 6 0x25e400083c90d9e0e443668c27234a124418e81f3125209c406181130946240481a856f0975044e5658ac9020f094c32841058ed606c40304013830a004a036c06d007503f61ca83ea819f2a44219873c80db1c9c03640858d5e20fc0c7800107923b6c6c18f51184e01a41958937120a10cc5d08bb10a6a17f43de8b4e80fb17740008039004101b61c0844717f5015e094825f00da03f41398229020a16ac02b822705e21c5c5ac91910b8e0c6403e804905f6099c5e28863179e07ac11584c080fb00ec2d5821f019e088c32f829480af00ec000810501fa08a403683bd009e0b7439a85fb0b4235a40a28085044a143c03e847f04da0e0c20f85551f5a044c02b4105846603f603680bd825218d405e40cb9372226a05ec5ab017901b6000806d04e608a411980d704da0b84042822705e21c5c62886cd0ef2032c17d8f71046a0394175822316b2464406f40cb8002035c00f80cf06ad0216114809d028a08d4252808480db000411f806d0196035c07e906903ee2b0a07ec00101ae018407e82ff01ca21042048407174a0fe431e830902071c5c5458ab315763474251829681fb000406b806104be3b6c1fc80f7869218f4420818f0cf20e4416f8497092217040d582cd15160e7440f40e58e520dd206bc03b0b9e061432b801380260e3c292895c819700ec11f83bd009e1cd404e85fb0b420514112850f08fe195c20f80b11b421892058c6190c4901b601d8001047e097c16e80b100da032c067c03b077a248a065c34900c221041fc818f1a0a417c3678c27185a0e442c48abb157207cc6ef406d8076173c0c286a906d100e601d818500710086000818500420fac1f083e7084a2f4422d8863070e073c3d0806c816300ec1de86fb02fe0bfa04fc03b04421002045c001030a1d5c010803080db14b43ae808b0dbd00e615986d908261e4437e4031800206141f38425088e2194019865b03f9008601d800107de104c42193410f2218c43d4400f892e08ec3568e671b12406c25480308003000401c83cd004207d43bf806c8003003c00083ad048501b60658038801f00e41e68001001e00744cf80390016000400781d10039003e000800f009200e41e6806d0c921482036c001001e0124010c1550071003e01d81290072027c10f800f004202c411b8227044603ec0368234816300e41e681af03a5008604f887f0071003e01d8349013e00e41e6821f0b56008409480010716137c09f804f10fe17ec0668153016209cc1098237044608d43568713115e2e4406790d71706064c24881030cea003a067c3490d5a207c1a283cd0e260a243c18141032e00cc8c88595090e033c28384a50a0902c601c809f10fe04a41e6864903a5027e04f819d0465027e11980f7007300e40f34065875a0c2a029c7dd0a560b6201cc00100a600e42798931047e027c50c8179009202741d6801510ca196c0a38064813f000450c8179013a01240be8064813b00ec3948d69029a32ac0c84099807603ac087814e811716cc01d406b8a121bba029c03b00020e2c01c80530e6e08fc51d801d02521c8c0358055002a01943e480790f6e02dc0f0811501de0e140a58cab04ae1bb407540798c3a14ac008406b80760e2c39385fb056a0e0432387b703c20454212814f01d6131466e86ee80a700ec01c80010716010451d8de9061a472c68a8119176e0562020c203007500e6000803909e624c4020800107322a24549898d151a428435680e4808300040208049075a0e645448a93131a226c7c6864f0ed602c2024c39904cd01060008399152100e6000838b047e00e451d8723068643b400e800100922f04020404987562992020c0011cae0eac4808ce514b60fec7c68ec5042100e601d823f06ce000412f8039046a08a41d6824305ba087c1138223066a0bfc72b818b206a1ab40024039800200e4024802712561bfc00083ad174a290452283fd0081012601d803904be08fc3f9812905ba0bfc02980150091014e1a48ba5154e2bdc55c8ac924f20fdc66b83fd092a16a42518ec51202352c457819705ea391a024c04915a62b0c28584af1e0e1ab46128b910a0a035a024c34919ca1ab47de8253023a10b41fb8d9f0092014c45c8093092e06dc0c083d480a7240417440499caa2e9455980419d8a24042b740398076000411f821f004e1bfc01d8001047e087c495803912f20eb444d403980760d24000821f004e173412f80390e4a0eb46728a410d5a125c24a8d9f085a0fdc04981fb030220a40db83d4807304c42f6857125e602e2013c3ad149500761d58214802b2e9444d4011870e18940cc8d668003005401c804900a60004113821300220f3413c83470b560044133823704620cf41e682730dae207c45782e10d62009c16283f507e61294844831d0c9639ca000c03900a608dc1648213002a01240088267067a0f3442e82730dae007411185b1103e0b843578001042a0d1c5108deb0646041c08283f507960262000c7db0e5e30e467f84a5084a122c000401d8072014c11b82c904260054024801104ce0cf41e6806b042a00741a38deb064609b414482d3051a0fd440189bb0d7614ec020406b879a1cbc8b780fd04d9014e01c8213002a012400883cd00160b84109909304cd00461a483cd10ba09cc36b8367013e004411387171012088c2d88053046e) (ReplayFast.packedGroup 6 0x3c11b812904520bec45f88630fee0ed200ec25f001e062c001804904ce08dc0948001079a08a417d88bf03922f544318bcf046a1e8400e804b044624041f4835b11de2e644738f99066e07747c080a108d9012e000800f0316000c11b83cd0452072417d8bd5046a218c3d0801d0112089c11983a71eb604640c0401d8ed606543768a2d015e043c07580d28007032c0c5800f0002000c0af822902a6088c32f8865084a0c02001c18b00060d9c007823702520f34114814904460bac5e581c9117e24041f4835b115a2e644a2810d003a08541658323198a0a9c7cd824500962d647ad818d0c810436065800104be027c086825103223ae40e28110821b000c1b3818b001e0c4411a82810b4e07bc1204003801e062c11b827300020f240d1815f0b5608a4086801d042a43ec19188bf06320e940968637030e2d64212800302fa088a086c18b0002003c0af82290356088c32f819d021906ae0c584fb0465068e0c5800f046e09cc09483cd0452068c00e8215064622fc0a4822305d6128c48083e9074a22b40969191092e1b2c02581fe8347062c1e68229001e0d9c11b827304be052411182eb0946240445f83e9074a2e64096919105e21b04130881f062208d405a828082930f34065818b001e00040a48de9046a1094182419d98ea05520afc0190892057c3f1833a833707cc0b6419995e21e2c45a418181aa06020c5c18b1cc206620c5c199001e04a43bf81d2806b03240278035145a1f843f186e30382483a0a9c18b0002032c0a98de906f609d45f04199801e0ea20cbc3cd0ed60a241d382ab02320c3a0cac76b038e0a220c8c44702bd062e00781cc81570d24055413d869204f2021c34904b900ee021803a83130d240cb418192e600ea0bfc2dd007503ae075803a82fb08b401d40ef81de00ea0b6c3490b11057e5fd803a82b32f8c01d4155a26200ea0a9cb8b007505461a4870a829b0d2448841418692231209dc349043904761b2803a8233104401d410b844200ea06fc3b10075032e1d9803a81930ef401d400f801e21fc119800f0017002c05ec15b079901de56481a315dd015e04983191cc2400416885ab0c6a032400083c9086a4af47808378802b195c009400f869204a402b800f042a09f400e8229017a01541788233002a0bec1338bcf10c601dc18c85ab05e62f148c881eb0506481a03bc227042a032c00e821510ca196c43187a104ce089c00085f100ee178c2f284a509a203d420684ed06e600e413181df04d901de0008291023201dc1d34015844e0bc4094836701be0c6417980d5002a17c411184a3178a197c7e984351cbe220206fc01f01970bac1118b592322037a05ec00f00ae007410a822904fa04a405e80cb05f6099c5e78865023a0c641c1865f0c4e08d467286ad03ae0d6c80d810a823b0d2400e821510ca196c43187a10196099c17e85a10bf609cc09481e30232189c1118f9901be0ca463d81eb0922066a06fc273000218c4009826d18a2029406f41198076099c10a8001046a0a440eb80391956061437680f50f99032e26f812900020f241b3806d027608d4175822319ca1ab45e58097074a0fa44bd881f1152012c08c80cb1fa6030c44041198692088c139832918f602fc24882c3118607cc13740cb846a33941fd891711fe0d9c00083c90c6219041a9818f031209b414d846f1d622dfc26b40bd801e08ca00ac03b0766054407a81191fa6088a007c0570252000411f80cb18d2005405e89b914de2b0c8348a9d1b2a024c44d84950026003c3038af719561f2436f40bd80ae032c00a823f017a00040a0834918d22864000863100260184420813f0c7a063c76d8129072203dc16f8e55041208340cb811d029a051c7ad843303d5047630c85f1016202e4314802f0bca120c269930b25a5005611f811d00760ecc1a18014823b00ec1d98057019631a411f8001003e00c4834850b03da170c318835280632e9400080310c620d4c030884100760fbc1c882df04120b341b280d51eb62acc55d84a3012e22c2089c031023a044a018c03100010476000863106a601846828c2c819708fc02b8129023a055406584df0fe6056431a815282b3439431a883f00c225e43a08a1910860b440948319081208442b788ab257a29943d1804b1d6e218a0aac11d047e000409d80158252005209dc03b07662e2c6f4811906f604ea08ec03b047e015c000811d02aa15a45378a9d0126038c0c280130bfe195c2098f2281c7018457f8d9507221abc052832701c5055626f813f0c4e05340a9c83f07f21dac0d8414d974a04fc36b87f3000218c40098061108205340a7c71914b2299c52f8e55029d05360c780610c7a05320a7cd1d02bd053650c81291caa0c7403488ad12d2012c0a38433010a218c5e78a671d6e1f0a0a3ca95151a128c48088b0827f000409f814190860fe41f780fd830a03f4009413fa1ca25e400086310026018468283911ea21b3c3668c270c7e0c742f98a93020e2a52009c0130075047600084df047e015c00f806d21ca25e40898a6f0a162b4c57b809300fe1ab4652806906562e4449b8905023a06141b4861d03f9047665286ad00020f240308aff1b2a1b3c3dc89af041a2d3a089c001022600c642183f907de06143ab803082270d9c000863106a60184420818f0c7a0d2487280611a0a))) (q (q (ReplayFast.packedGroup 6 0xfe431e818f1db6003c26f8841080e0c244978313124e000c028800107de1b5c1c880350d5e360c04284870922051c2c98517099206ca01ac003149a299c5658167094610d418b886308da04cc75b4031804201840078edb07f22104004863d031e0074203830911fa0c4c49d86310fe6058405885110053000c00083c905be005c357875516ea07c46154017949a299c0338aba8013000c00e8a3b00420184007884107f2063c76d8ae515da002481b86af1b060214052820d1ea20c244978017158e240443e872d179626bc3a740179522005c594401d80420184007884107f218c476d800104be002400e81ed004a03dc06f8030804b1ca430c80b1005e1b9c2848cdf0d0100760108003001e0fe4030884104be002431e818f02c204d40bc8407004a2bfc357801c804b018442083f9031e3b6c31e8407063a23bc0a38433000602144e682b88013063c0308edb15ca2bb481b86af059a3d44184816d125e00240f8851680431d04010800f00021f241518015047d004e0ba872721ba03a498584c502ed003e00783cd02b6008c007c00f00260184682802923ea20fc0c78979184e1b347a88313061224bc01a88691d5e1d4c0128535086e10d45ba81ad15f100d65378af7160a3ffc57f4029802601847308028804b00940dc8aee8053004c6828061001e000c51d883f1082101c0c78979006a00a45378af714aa1cc457f850b15a618f43dc85c117220c4c03883fa805300d40078029022604fa014c01315ca314401440358026018441f8d051ea200d40148aec806b004c0308003107e18c46828619030630b455d822f06e100a64bc80611082101c6828ae5020e2b8a009c1e70e82008400081850052004c32b81191e4500a6576808b00f9009618c856e801f003c05e800f00470f343a080218b5618d400083c91086170c204840700523ff441f854300d20cc449b88df1f7611d41cd401d8a160072007c00f1a0a018412f883f1082063c1c8807f184e0076367819b103d003e12f8003003a25e4007830b028601942d48ec5004618d431e8021057e03fc28980251082101c18e830911de2734300402580060c2c6b0883d120210cc386819880473b142d48979107e210c6b0817305a224045e5881302ce3b4c0cc40218002027c06f863102ca0a8432d838f190611141268d26801f00743a080010fe6003c06b803900460082007c97900020f242d586351ffa4004007889b0126101c2e1883f01b2150c1c980690662002435c8f75126e237c1b5856b0069008e00080d701162bb200ec741000600041e48023061625e400e80250c6a16ac7fe9001107e3aa44ab80d9080e35842a180690662015c1c9893711be2f3c056402580460004024883f0c62009415082b10c3200ec0b240498002065c150401d8006008c4bc830b0002037c1bd8eb90066156c00e86350b56400441f8ea912ae0b446b0854306320c244c98198803b037c75c837b0066027c00e802502de05dc3188293107e154c0cb821a80471734011804912f218d42d59001107e0b4444d8ffd1d52024c06c854307b20c745ac8f750d8212440fc8929067e22cc3708a928093008c3a0800101be0dec75c80330ab625e400083c90c6a398442182d10b563aa4049854300d20cc449b88df1eea124401ac5190135008e000818501ae00e400e802180422bb200ec0df06f61d5c1058032801f2b240538af68007003c0c582c90316000c1338049001e08dc1398129003a08541918035059633143d085630096088c03a885d079a16c404080a101521a5c03d80230e82085c17240a1879a21743d08425085e10c443988a507d2196c3578201103d02060c58003001e012400e8215006a08dc66282cb0f42158c025822304ce09cc11d8b83014217445f6820d08620d040ab407584520bec45f8901030e1674236404b8316003c11b8323009204a400085cd009601d40e685f10cf621cc212844b0142020411a40a1801e062c11b89d1189e14ec011407584520bec05d404b84ce0f3411482fb117e2e842369027105100d60c5801d042a003c001804904ce08dc13980010ed60a243c087830046109417d842f0862012c11a86ad047600d464b8bed04461eb425a835f0ba1012e03a8338806b1ab41838c968047062c0078237064609cc00083c91bd6061c0a8401d801e062c0018267046e09cc000801d0046012c11180350b621a8c11a822901521a5c103807b0e820314178919101b501ee11b827304da0b4c14682ed0211012e011801d04be003c0c580030092099c11b8273000216ac0258089046a0d5409181cd0fb617c433d83bf00f5022635687931706313c40f901b09220cfc24d846511e20f8c623813a809700740c585ab0046097c00780030092099c11b812904520bec18c88bf174243ec5ea8863076a0244119865b046a1e8419088f111f22cac4e6836c80470074064800f0316000c000876b0512012c0118035046a01d406287db02d60ce417987631dc603541ee8277023900d600e818b044616c4007800304ce08dc13986ad02f6207c19f83410d2e16fc31640238006003c0c5801d00960004144876b006a1ab411a87db004605aa01ac76b001e0a24001818b003a012c00085ab046e1e0c3c0826704e604a480d881f067e062431b91910b8a0bc41b085f50cb600d2025c18b0092) (ReplayFast.packedGroup 6 0x1354010800b8e32298a004c00b079a002400384810c6a0fe400780c50001002e0f38009801600240ad8009001e1ad400c8f770c6a00842ab401980420072004c003001e001c000800900c2006401183ad07f2210431884e70c7a18fc203802513020c2401487470206001a014c001033e003a00cc00900c2000c007825f09be04d40bc83f9108218c41f7818f1302006431e840700d20c2402d895300522bfc54e850b0d5e0c9c80d816d0b461b4a014c0031302051c2198ba110c62f3c014839f0cd6153c1d24029949a2914013c9010e5900660078135000e1bec00084cb003205d40354023800e000c38b8a42803b033c576401987c20f9c5e8862880130024000400f800e033400c800b000e1bfc00c800f003a001c11f80cd00420fe431882ff000601847308183018216a404b898100ed00860038001002a18d475486c71cc100761db80068033001c37f8234801f001c00186ff004d00363d08231120d002600a823e800f000c0048243075a001c1e680090006090c389800d046e16ac13980010792008c007826d00320a24169828d192a26ec13381f30be60d043f6893d058e1ff440187a70b1d003e00e800d000e00043ed800f0ab61b8c7528338801f0024003800d046e000c12183cd0e2600740008021001e1d0436b802310ba09cc1e486050052088c01687830ffa036c452826705ce112419c402d846e09cc1848151074a1c341738425067100a63ed80010006090c13983c9101219ec5b18267106245c40198425010e1c3440d804502a100860018243079a008c00082730792023471b82231012099c21883970e1a0c840a8401d8012003411b8007079a16ac1398001046a007413680190512099c7ff8088803b0024003800d046e000c1218235079a16ac356881f004609cc007801d0042088c5c680fb009a1ebc07840238b560b0200ec009000e003411b8235079a16ac356881f001e0084139801d0f261eb402182d722fa099c2b585650476406c1a58612803b0024003800d046e00a42e683cd10ba09cc00083c9074a0fec011801d00c6137c0784029832605ec021826680470d6c037828b11be18dc04a40218d5a0f3400182430e2616ac0008273079206a40468e370fc6088c33d8873202a109413382bb0e1a406c19f8151031e0f62007c34f000d0036004828f000f002400083c90452001c136800d001e08dc169831b051a0c9426d8c790ee60082007c0090006090c003826d18a209cc3f9802d042a0294007830901c200c42d58028801f1fcc01a8023001e0024114800704da003439683a510c2218c33387b505f6088c18f82268063000c3f9802d00a2002410a8023001e001c1708243075a393c0ed80e1008e04dc11380f50e4e05842d0822305d600c47cc9191062a09a421282fb090e1b3c2c9876b174e0e2201ac009005a0854011800f0006090c1d68229063210dc480886310ca088c1078161044d00b600780090452000c121800704da003462882e1075a09cc00083c904be005c5e7886516fa00b41d289090612076c02c402d84e607640dd931d0155003e00482290006090c003826d001a3144170827300020f2411a81b50536318c1298d331ee230fc2f781bd11fe003c0528eb10b7a3ccc2a880e109ae2db430685c4801f002400382e1045208d4129826d001a34cc7b881bd012223e40da85ef122a30fc631829b016a1cec0b8400d886a3802003c0090006090c1148273000e08dc45f800f063216ac87d8713074a0fec00e84df05820032014c6370b89003e00080090006090c1d680070052008c1148237117e09cc0078215064600b411182eb094624041d28941006204b46628f9b0c822d64006403183b63e54237402d82c20e9c07681190556014c12a83c4801f00041148017001e218c43287a10cb6059432b811905560b6431083ea805308dc1148273046a0c443568beb04a60c14118805f084a0bec07c81db01c21d0c09b40078e8200240018243075a08a413980010fe6008c00a85ab0e26001c053823504461f247bb822705e2464401482150ce23d94252893b0df201cc18940298012008c00080150b56000c1218007046a1d043f98229014e088c7bb82f12322089c5ac8319075a09cc12f80170d6a1e8c133822b1f09001e00480030486008c00080150e2616ac11483190fe61d041d6827307921ab42538253034a02441be83e907f6207c4aa88f9125a24dc0188223005208540938007029a118c219849105761e3486b40078b56001c05f80c3018e14642e282f3026e186c31885ed0b420dda014c001002a1fcc3a0825f005200b2018c00107922f1406e8fd2805b000c1218713075a09cc13382fb067e046c15d8637027900a612f800106ce037c75c809f016a0dec01b8d8906ba00cc25285990bd61614294811e802b005408c80fc80470024119402183e21ffa00ec0090b56000c121827305e20bcc8c880d9025a00b200bc42502aa0bea004c009079a056c0118008801f042c125400983ce00841fc86350042018442083f9031e3b6c3f9801d0c7a101c1898309127623f4497800903da000c00b80291b0626bc29a815c801300c401080610006003c76d83f91082002431e818f00020f2400e8407061228ec028803514de2b4c57f8d950a16038c4dd9037090e07cc0a0859301860dfa01ac0611082)) (q (ReplayFast.packedGroup 5 0x740ea801f002e1c1c15b401f800a032c1e687c90d6a005403c80550f6e02dc08a81e101de052c1c28cab04ae1bb4075401d8006000400c83cd03aa023c002809d020a007400f827b0012000400181e9079a008631e863f000e000c0108e5506110086000808f004e152a00fc001000600547c6832e803b000400287270bf6032c036864707020cbc0f0809919ae131475e4019800207540028627003e03942f8820508ae0adc05c805d0e36134c26881170d22103406886eb003209ec1578d828033001428483cd002a4a3487c84550271005e00280df0e6d0016002887f00190016000801703d2023c00c8b2d0002000c00b81e9011e006432f8635000a0f240b187bf0f8224041ad88df012900660008163011e005c002801904f607a44808e57003a03cc1fd401d800600741fc8003000e18f431f8312803b39540014019802a006a00bc00102c6023c00c8017056e001c00186ad0e0618d482f90bd194a008c0d28308802f000400c800d000a058c000808f003a008413583c7174219943318c9b002e000a011ce45000500862f680df02563ae4321401d800618d4005c5ab001500660018001001a00140b186ad011e186400a827b055e13ac1b8401787f63984003800301260842006c001014500160008017000a003415b40178002001415b832f00320f7a007cf8d00050036000832f05ee0004001800702c61c0c356808f20be07a485e8ca50c7e0c4c01086690cce0fea002c001065e058c356800d04d6001484381e8800b0004002800d002e003c011801d0c3202c431480b318ca17aa011c001003a060a006c001000a005c007832f001a0064010865b0002007406f86990c4a18a42968c3b004600cc12683848047037c0e582490c750086000812e80330004001800f002e0cbc00681311f1a2ef43b58362802f000c0009095065d0016000800f011e0cbc0b186ad002e07a42d484b3000216a4094825f06ce05fc1028701095e395c6cf86690d5a00142ec40178002000c007832f07ee17c48008619002e006400ec63105ed00662f881e4802f168439a8145009e143c23f841f18221892007c001065e006c006c001048d002e0008b5904090026000800319e209ea003c001050d000e11e8001800e00241648009051e0024114800f000e000413e80170e2e089c0058003178a0404111400380160024007800704fa1c5c113813504ce005c114800304861bec0b0822305d603fc431800d1421002e11980098012001c26a801910fe002a00cc009000e31a426a800f0ad200641fc800b0c6218d40b08ba5029e003c00386fb000200bc1c0400b8016001a00cc009000e) (ReplayFast.packedGroup 4 0xa00040014005879a0012000ce6100021dfc0014005800a079a000c0050002096a002c00d10fe0004004826b000e023c00286a303d1001600180070c6a20fc0018001000a001c31a82af1eee002a004c009000e398400140098006000400282af0d6a006c082845700063364003c001001e07a400c81a7000e09ac0bc83cd011e0754970832f002a0022003c001002e0adc008870700020f34047800f03d22404008827b00260e8400180071caa024c01e8308802700040018007084a0f340478005002e004400e832f055e09ec72a8841007a204c1f7855b04aa0f9c2f082d500260964019401d8c9e000a008c001000607540078005002a00fc1979309000a1f243b086bd1dc60d4400e400f800200140ea8161040a003c15b801104f60abc0d040118002000c30c8010801f0004001801f03aa001401082af001e0cbc012863107f100861e68005002a1154041401f800207540028161040a18641e6801d04f60abc0738001000a05640aa8041024200ac202401d8002000c008c015065e0fdc7c68003000a1f2400885250a561dac3b18169197e18a200cc001000607541e68005003207a400e83c7003e1f2400a832f00420a6498487628043000c000832f07ee04941e9401f80020026001827b0042002200ec0010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474881 : (runProg 6 (evenMask 217) (s2474881,get4 s2474881 0) p2474881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h42 h44 h48 h50 h58 h59 h61 h122 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474881 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2884 u64 64) u184 184),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z3980,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1492 32),(R Z2270 u106 106)⟩,⟨⟨(R u7 Z286 7),(R u128 Z3301 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z4059,Z986,Z986⟩,(R u65 Z1673 65),Z2418⟩,⟨⟨Z486,Z3521,Z486,Z486⟩,⟨(R u71 Z1142 71),Z4162,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1839,(R u50 Z2650 50)⟩,⟨⟨(R u6 Z638 6),Z3903,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2003 71),(R u50 Z2765 50)⟩⟩,⟨⟨⟨Z35,(R u122 (R u121 Z2973 121) 122),Z35,Z35⟩,⟨Z873,(R Z4000 u48 48),Z873,Z873⟩,(R Z1531 u96 96),Z2311⟩,⟨⟨(R u71 Z312 71),Z3323,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z4080,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1744 u106 106) u114 114),(R u128 Z2475 128)⟩,⟨⟨Z519,Z3611,Z519,Z519⟩,(R u32 Z1178 32),Z1883,Z2666⟩,⟨⟨(R u70 Z676 70),(R Z3923 u48 48),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1387 32),Z2054,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z4018,Z919,Z919⟩,Z1553,(R Z2353 u48 48)⟩,⟨⟨(R u1 Z379 1),Z3385,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4111,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1773,(R u50 Z2547 50)⟩,⟨⟨Z559,Z3742,Z559,Z559⟩,(R u57 Z1232 57),(R u6 Z1923 6),Z2700⟩,⟨⟨(R u71 Z714 71),Z3942,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1423 u96 96),(R u42 Z2135 42),Z2824⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z952,Z4039,Z952,Z952⟩,(R u32 Z1592 32),Z2395⟩,⟨⟨(R u42 Z434 42),Z3469,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1102 70),Z4139,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1800,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z602 u5 5),Z3820,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u122 Z1314 122),(R u7 Z1967 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z772,Z3962,Z772,Z772⟩,Z1462,Z2214,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z2896 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3984,Z845,Z845⟩,(R u32 Z1497 32),Z2276⟩,⟨⟨(R u7 Z294 7),(R u128 Z3311 128),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z993,Z4063,Z993,Z993⟩,(R u42 Z1695 42),Z2422⟩,⟨⟨Z495,Z3545,Z495,Z495⟩,⟨(R u71 Z1150 71),Z4166,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1848,Z2654⟩,⟨⟨(R u6 Z648 6),Z3907,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1374 u89 89) u123 123),Z2014,(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3052,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z894 u114 114),Z4006,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u32 Z1536 32),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3351,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z4085,Z1037,Z1037⟩,Z1749,(R u128 Z2481 128)⟩,⟨⟨Z527,Z3645,Z527,Z527⟩,Z1193,Z1890,Z2680⟩,⟨⟨Z686,Z3929,Z686,Z686⟩,(R u32 Z1392 32),(R u57 (R u42 Z2067 42) 57),Z2810⟩⟩,⟨⟨⟨Z162,(R (R (R Z3184 u58 58) u64 64) u190 190),Z162,Z162⟩,⟨Z926,(R Z4024 u48 48),Z926,Z926⟩,Z1573,Z2363⟩,⟨⟨(R u1 Z386 1),Z3412,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z4126,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1778,(R u50 Z2554 50)⟩,⟨⟨Z569,Z3750,Z569,Z569⟩,Z1269,(R u70 Z1938 70),Z2707⟩,⟨⟨(R u71 Z723 71),Z3946,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2833⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z963,Z4044,Z963,Z963⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2401⟩,⟨⟨Z448,Z3475,Z448,Z448⟩,⟨(R u7 Z1113 7),(R Z4144 u48 48),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1820 u44 44) u164 164),Z2627⟩,⟨⟨Z610,Z3825,Z610,Z610⟩,Z1333,(R u7 Z1974 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z790 u96 96),Z3968,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1478 u125 125),(R Z2221 u123 123),Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z2903 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u50 Z852 50),Z3988,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1512,Z2283⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 (R Z3315 u96 96) 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,(R Z4069 u48 48),Z1000,Z1000⟩,(R u50 (R u42 Z1701 42) 50),Z2430⟩,⟨⟨Z503,Z3553,Z503,Z503⟩,(R u71 Z1156 71),Z1852,(R u50 Z2658 50)⟩,⟨⟨(R Z656 u142 142),Z3911,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1378,(R Z2035 u48 48),Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3092 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z4010,Z898,Z898⟩,(R u32 Z1540 32),Z2329⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3372,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z4089,Z1045,Z1045⟩,Z1757,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z532,Z3663,Z532,Z532⟩,(R Z1213 u96 96),(R Z1901 u69 69),Z2690⟩,⟨⟨(R u7 Z695 7),Z3933,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1403,(R u57 Z2076 57),Z2814⟩⟩,⟨⟨⟨Z188,(R u128 Z3198 128),Z188,Z188⟩,⟨Z933,Z4029,Z933,Z933⟩,Z1579,(R Z2376 u106 106)⟩,⟨⟨(R u65 Z405 65),Z3422,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z4130,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1786,(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨Z577,Z3756,Z577,Z577⟩,Z1277,(R u70 Z1946 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z730 71),Z3950,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1449 u157 157),Z2185,Z2837⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3257,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z976 u148 148),Z4048,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1640,Z2409⟩,⟨⟨(R Z472 u106 106),Z3495,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1122 7),Z4154,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1825 u44 44) u164 164),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z618,Z3895,Z618,Z618⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1988 71),Z2756⟩,⟨⟨(R u1 Z798 1),Z3972,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1482 32),Z2256,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2926 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 Z860 50),Z3996,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1517,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4074,Z1004,Z1004⟩,(R u50 (R u42 Z1710 42) 50),(R u128 Z2467 128)⟩,⟨⟨Z510,Z3560,Z510,Z510⟩,Z1170,(R Z1875 u5 5),(R u50 Z2662 50)⟩,⟨⟨(R u70 Z668 70),Z3919,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1382 32),Z2045,(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3097 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z4014,Z905,Z905⟩,Z1547,Z2337⟩,⟨⟨Z368,Z3378,Z368,Z368⟩,⟨(R Z1054 u69 69),Z4107,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1768,(R u57 Z2503 57)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3689,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1225 57),(R u6 Z1915 6),(R Z2694 u114 114)⟩,⟨⟨(R u7 Z703 7),Z3937,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,(R u57 Z2083 57),Z2819⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 Z3202 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,Z4033,Z942,Z942⟩,(R Z1584 u96 96),(R Z2381 u106 106)⟩,⟨⟨(R u42 Z425 42),Z3441,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1093 70),Z4135,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1796,Z2606⟩,⟨⟨Z590,Z3813,Z590,Z590⟩,(R (R Z1293 u58 58) u154 154),Z1952,Z2729⟩,⟨⟨(R u32 Z745 32),Z3956,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2841⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3293 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z4054,Z981,Z981⟩,(R u1 Z1655 1),Z2413⟩,⟨⟨Z478,Z3505,Z478,Z478⟩,⟨(R u7 Z1129 7),Z4158,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1832,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3899,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1354,(R u71 Z1997 71),(R u50 Z2760 50)⟩,⟨⟨(R u1 Z806 1),Z3976,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,Z2266,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2885 u64 64) u184 184),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3981,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1493 32),(R Z2272 u106 106)⟩,⟨⟨(R u7 Z287 7),(R u128 Z3302 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z989,Z4060,Z989,Z989⟩,(R u65 Z1679 65),Z2419⟩,⟨⟨Z487,Z3522,Z487,Z487⟩,⟨(R u71 Z1144 71),Z4163,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1841,(R u50 Z2651 50)⟩,⟨⟨(R u6 Z642 6),Z3904,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2004 71),(R u50 Z2766 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 (R u121 Z2976 121) 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z4003,Z876,Z876⟩,(R Z1533 u96 96),Z2317⟩,⟨⟨(R u71 Z313 71),Z3325,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4081,Z1032,Z1032⟩,(R (R Z1745 u106 106) u114 114),(R u128 Z2477 128)⟩,⟨⟨Z521,Z3613,Z521,Z521⟩,(R u32 Z1181 32),Z1884,Z2667⟩,⟨⟨(R u70 Z677 70),(R Z3924 u48 48),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1388 32),Z2059,Z2807⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z4020,Z921,Z921⟩,Z1560,Z2357⟩,⟨⟨(R u1 Z382 1),Z3386,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z4112,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1774,(R u50 Z2548 50)⟩,⟨⟨Z561,Z3743,Z561,Z561⟩,(R u57 Z1234 57),(R u6 Z1924 6),Z2703⟩,⟨⟨(R u71 Z717 71),Z3943,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1424 u96 96),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2829⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,(R Z4040 u48 48),Z954,Z954⟩,(R u32 Z1595 32),Z2396⟩,⟨⟨(R u42 Z437 42),Z3470,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u70 Z1103 70),(R Z4141 u48 48),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1806,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z605 u5 5),Z3821,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u122 Z1315 122),(R u7 Z1968 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z778,(R Z3963 u48 48),Z778,Z778⟩,Z1468,(R (R Z2217 u105 105) u123 123),Z2847⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3985,Z847,Z847⟩,Z1499,Z2277⟩,⟨⟨(R u7 Z295 7),(R u128 (R Z3312 u96 96) 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z4065,Z995,Z995⟩,(R u50 Z1696 50),Z2424⟩,⟨⟨Z496,Z3546,Z496,Z496⟩,⟨(R u71 Z1152 71),Z4167,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1849,Z2655⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,Z2017,(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 (R u122 Z3089 122) 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z895 u114 114),Z4007,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u32 Z1537 32),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3352,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z4086,Z1039,Z1039⟩,Z1751,Z2483⟩,⟨⟨Z528,Z3649,Z528,Z528⟩,Z1196,Z1892,Z2681⟩,⟨⟨(R u7 Z688 7),Z3930,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1393 32),(R u57 (R u42 Z2070 42) 57),Z2811⟩⟩,⟨⟨⟨Z163,(R u128 (R u122 Z3195 122) 128),Z163,Z163⟩,⟨Z928,Z4026,Z928,Z928⟩,Z1575,Z2365⟩,⟨⟨(R Z391 u137 137),Z3413,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1073 6),Z4127,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1780,(R u50 Z2560 50)⟩,⟨⟨Z574,Z3752,Z574,Z574⟩,Z1271,(R u70 Z1940 70),Z2712⟩,⟨⟨(R u71 Z726 71),Z3947,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1429,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2834⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z3245 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z970,Z4045,Z970,Z970⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R Z2404 u48 48)⟩,⟨⟨Z450,Z3488,Z450,Z450⟩,⟨(R u7 Z1116 7),(R Z4145 u48 48),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1821 u44 44) u164 164),Z2630⟩,⟨⟨Z612,Z3854,Z612,Z612⟩,Z1336,(R u7 Z1976 7),Z2753⟩,⟨⟨(R Z791 u96 96),Z3969,(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2222 u105 105) u123 123),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2904,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u50 Z854 50),Z3991,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1513,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 Z301 71),(R u128 (R Z3316 u96 96) 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z4071,Z1001,Z1001⟩,(R u42 Z1704 42),Z2433⟩,⟨⟨Z504,Z3555,Z504,Z504⟩,Z1158,Z1863,(R u50 Z2659 50)⟩,⟨⟨(R u70 Z661 70),Z3912,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1379,(R Z2037 u48 48),Z2783⟩⟩,⟨⟨⟨Z88,(R u122 Z3094 122),Z88,Z88⟩,⟨Z900,Z4011,Z900,Z900⟩,(R u32 Z1541 32),(R u42 Z2334 42)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3373,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z4103,Z1048,Z1048⟩,Z1758,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z538,Z3665,Z538,Z538⟩,(R Z1214 u96 96),Z1905,Z2691⟩,⟨⟨(R u7 Z697 7),Z3934,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1404,(R u57 Z2078 57),Z2815⟩⟩,⟨⟨⟨Z189,(R u128 Z3199 128),Z189,Z189⟩,⟨Z935,Z4030,Z935,Z935⟩,(R Z1581 u96 96),(R Z2377 u106 106)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3424,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1086 70),Z4131,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1789,(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨Z578,Z3757,Z578,Z578⟩,Z1286,(R u70 Z1949 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z732 71),Z3951,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1450 u61 61) u157 157),Z2188,Z2838⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3263 u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z977 u148 148),Z4049,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1644 1),Z2410⟩,⟨⟨(R Z473 u106 106),Z3498,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1124 7),Z4155,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1828,(R Z2643 u113 113)⟩,⟨⟨Z619,Z3896,Z619,Z619⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1991 71),Z2757⟩,⟨⟨(R u1 Z800 1),Z3973,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1483 32),Z2257,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2927 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z863 50),Z3997,(R u50 Z863 50),(R u50 Z863 50)⟩,(R Z1528 u96 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z4075,Z1019,Z1019⟩,Z1720,(R u128 Z2469 128)⟩,⟨⟨Z512,Z3599,Z512,Z512⟩,(R u32 Z1172 32),(R Z1876 u5 5),(R u50 Z2663 50)⟩,⟨⟨(R u70 Z670 70),Z3920,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1384,Z2048,(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3158,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z4015,Z907,Z907⟩,Z1549,Z2339⟩,⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z4108,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1769,(R u57 Z2505 57)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3690,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1226 57),(R u6 Z1918 6),(R Z2695 u114 114)⟩,⟨⟨(R u7 Z704 7),Z3938,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1411,(R u42 Z2122 42),Z2820⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 Z3203 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z945,Z4034,Z945,Z945⟩,(R Z1585 u96 96),Z2382⟩,⟨⟨(R u42 Z428 42),Z3443,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1095 70),Z4136,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1797,Z2613⟩,⟨⟨Z596,Z3816,Z596,Z596⟩,(R (R Z1294 u58 58) u154 154),Z1958,Z2730⟩,⟨⟨(R u32 Z751 32),Z3959,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2843⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3295 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z982,(R Z4055 u48 48),Z982,Z982⟩,(R u1 Z1659 1),Z2414⟩,⟨⟨Z480,Z3506,Z480,Z480⟩,⟨(R u7 Z1130 7),Z4159,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1833,Z2647⟩,⟨⟨(R Z628 u69 69),Z3900,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1356,(R u71 Z1999 71),Z2761⟩,⟨⟨(R u1 Z809 1),Z3977,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1488,Z2267,(R (R Z2880 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z2890 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3982,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1494 32),(R Z2273 u106 106)⟩,⟨⟨(R u7 Z292 7),(R u128 Z3304 128),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z990,Z4061,Z990,Z990⟩,(R (R Z1687 u105 105) u113 113),Z2420⟩,⟨⟨Z490,Z3524,Z490,Z490⟩,⟨(R u71 Z1146 71),Z4164,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1846,Z2652⟩,⟨⟨(R u6 Z644 6),Z3905,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1372 u89 89) u123 123),Z2005,Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 (R u121 Z2979 121) 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z4004,Z882,Z882⟩,Z1534,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3327,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,(R Z4082 u48 48),Z1034,Z1034⟩,Z1746,(R u128 Z2478 128)⟩,⟨⟨Z522,Z3642,Z522,Z522⟩,Z1186,Z1886,Z2678⟩,⟨⟨(R u70 Z679 70),Z3927,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1390,Z2060,Z2808⟩⟩,⟨⟨⟨Z141,(R (R (R Z3182 u61 61) u64 64) u190 190),Z141,Z141⟩,⟨Z924,Z4022,Z924,Z924⟩,Z1571,Z2358⟩,⟨⟨(R u1 Z383 1),Z3388,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4123,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1775,(R u50 Z2551 50)⟩,⟨⟨Z563,Z3746,Z563,Z563⟩,(R u57 Z1235 57),(R u6 Z1925 6),Z2704⟩,⟨⟨(R u71 Z720 71),Z3944,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1426 u96 96),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2830⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z957,Z4042,Z957,Z957⟩,(R u32 Z1601 32),Z2398⟩,⟨⟨(R u42 Z440 42),Z3471,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1105,(R Z4142 u48 48),Z1105,Z1105⟩,Z1812,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z607,Z3823,Z607,Z607⟩,(R Z1316 u89 89),(R u7 Z1971 7),(R Z2750 u125 125)⟩,⟨⟨(R Z786 u96 96),(R Z3964 u48 48),(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2219 u105 105) u123 123),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z2900 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u50 Z849 50),Z3986,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1500,Z2278⟩,⟨⟨(R u7 Z296 7),(R u128 (R Z3313 u96 96) 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z4067,Z998,Z998⟩,(R u42 Z1698 42),Z2425⟩,⟨⟨Z500,Z3547,Z500,Z500⟩,(R u71 Z1153 71),Z1850,Z2656⟩,⟨⟨(R u6 Z651 6),Z3909,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1376 32),Z2023,Z2777⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 (R u122 Z3090 122) 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z896 u114 114),Z4008,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u32 Z1538 32),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3353,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z4087,Z1041,Z1041⟩,Z1752,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z529,Z3651,Z529,Z529⟩,Z1202,Z1895,Z2682⟩,⟨⟨(R u7 Z691 7),Z3931,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1394 32),(R u57 (R u42 Z2072 42) 57),Z2812⟩⟩,⟨⟨⟨Z164,(R u128 (R u122 Z3196 122) 128),Z164,Z164⟩,⟨Z929,Z4027,Z929,Z929⟩,Z1576,Z2369⟩,⟨⟨(R u65 Z396 65),Z3415,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z4128,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1783,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨Z575,Z3753,Z575,Z575⟩,Z1274,(R u70 Z1941 70),Z2713⟩,⟨⟨(R u71 Z727 71),Z3948,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1433,Z2170,Z2835⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z3246 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u148 148),Z4046,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R Z2406 u48 48)⟩,⟨⟨Z453,Z3489,Z453,Z453⟩,⟨(R u7 Z1118 7),(R Z4146 u48 48),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1823 u44 44) u164 164),Z2639⟩,⟨⟨Z613,Z3866,Z613,Z613⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1977 7),(R u50 Z2754 50)⟩,⟨⟨Z792,Z3970,Z792,Z792⟩,(R (R Z1480 u89 89) u125 125),Z2254,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z2905 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3992,Z856,Z856⟩,Z1514,(R Z2298 u173 173)⟩,⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z4072,Z1002,Z1002⟩,(R u50 Z1705 50),Z2434⟩,⟨⟨Z506,Z3557,Z506,Z506⟩,Z1163,Z1869,(R u50 Z2660 50)⟩,⟨⟨(R u70 Z664 70),Z3915,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1380 32),Z2042,Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3095 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z4012,Z902,Z902⟩,(R u32 Z1543 32),(R u42 Z2335 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3375,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z4104,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1760,(R u57 Z2499 57)⟩,⟨⟨Z541,Z3668,Z541,Z541⟩,(R u57 Z1220 57),(R u6 Z1912 6),Z2692⟩,⟨⟨(R u7 Z700 7),Z3935,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,(R u57 Z2080 57),Z2817⟩⟩,⟨⟨⟨Z190,(R u128 Z3200 128),Z190,Z190⟩,⟨Z937,Z4031,Z937,Z937⟩,(R Z1582 u96 96),(R Z2378 u106 106)⟩,⟨⟨Z421,Z3425,Z421,Z421⟩,⟨(R u70 Z1089 70),(R Z4132 u48 48),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1794,(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨Z579,Z3810,Z579,Z579⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1950 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z735,Z3952,Z735,Z735⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2839⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u128 Z3291 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,Z4051,Z978,Z978⟩,(R u1 Z1647 1),Z2411⟩,⟨⟨Z474,Z3500,Z474,Z474⟩,⟨(R u7 Z1126 7),Z4156,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1830,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z622,Z3897,Z622,Z622⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1993 71),(R u50 Z2758 50)⟩,⟨⟨(R u1 Z802 1),Z3974,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1484 32),Z2258,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2928 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3998,Z866,Z866⟩,(R Z1529 u96 96),Z2304⟩,⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z4076,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1742 u114 114),(R u128 Z2473 128)⟩,⟨⟨Z513,Z3602,Z513,Z513⟩,(R u32 Z1174 32),Z1880,Z2664⟩,⟨⟨(R u70 Z673 70),Z3921,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1385,Z2049,(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3178,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,Z4016,Z913,Z913⟩,Z1550,(R u42 Z2346 42)⟩,⟨⟨(R u1 Z373 1),Z3382,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z4109,Z1057,Z1057⟩,Z1771,(R u57 Z2506 57)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3691,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1229 57),(R u6 Z1920 6),(R Z2697 u114 114)⟩,⟨⟨(R u7 Z706 7),Z3940,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1415,(R u42 Z2124 42),Z2821⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3211,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z947,Z4036,Z947,Z947⟩,(R u32 Z1589 32),Z2393⟩,⟨⟨(R u42 Z431 42),Z3445,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u70 Z1097 70),Z4137,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1798,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z599,Z3817,Z599,Z599⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1962 7),Z2736⟩,⟨⟨(R Z761 u48 48),Z3960,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1456,Z2203,Z2844⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z3296 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z983,Z4057,Z983,Z983⟩,(R Z1661 u161 161),Z2415⟩,⟨⟨Z481,Z3517,Z481,Z481⟩,⟨(R Z1132 u151 151),Z4160,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1834,(R u50 Z2648 50)⟩,⟨⟨Z633,Z3901,Z633,Z633⟩,Z1365,(R u71 Z2000 71),Z2762⟩,⟨⟨(R u1 Z811 1),Z3978,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,Z2268,(R (R Z2881 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2895,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3983,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1496 32),(R Z2275 u106 106)⟩,⟨⟨(R u7 Z293 7),(R u128 Z3307 128),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z992,Z4062,Z992,Z992⟩,Z1693,Z2421⟩,⟨⟨Z493,Z3525,Z493,Z493⟩,⟨(R u71 Z1148 71),Z4165,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1847,Z2653⟩,⟨⟨(R u6 Z647 6),Z3906,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),Z2011,Z2768⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 (R (R Z2998 u106 106) u114 114) 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z4005,Z892,Z892⟩,(R u32 Z1535 32),(R Z2324 u105 105)⟩,⟨⟨Z315,Z3328,Z315,Z315⟩,⟨Z1035,Z4084,Z1035,Z1035⟩,Z1748,(R u128 Z2480 128)⟩,⟨⟨Z526,Z3644,Z526,Z526⟩,Z1190,Z1889,Z2679⟩,⟨⟨Z682,Z3928,Z682,Z682⟩,Z1391,Z2061,Z2809⟩⟩,⟨⟨⟨Z161,(R (R (R Z3183 u58 58) u61 61) u190 190),Z161,Z161⟩,⟨Z925,Z4023,Z925,Z925⟩,Z1572,Z2359⟩,⟨⟨(R u1 Z385 1),Z3390,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),(R Z4124 u48 48),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1777,(R u50 Z2553 50)⟩,⟨⟨Z566,Z3749,Z566,Z566⟩,Z1237,(R u70 Z1935 70),Z2706⟩,⟨⟨(R u71 Z721 71),Z3945,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1427 u96 96),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2832⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z958,Z4043,Z958,Z958⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2399⟩,⟨⟨Z442,Z3472,Z442,Z442⟩,⟨Z1110,(R Z4143 u48 48),Z1110,Z1110⟩,Z1818,Z2626⟩,⟨⟨Z609,Z3824,Z609,Z609⟩,Z1322,(R u7 Z1973 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z789 u96 96),Z3967,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z2902 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z850,Z3987,Z850,Z850⟩,Z1506,Z2280⟩,⟨⟨(R u7 Z297 7),(R u128 (R Z3314 u96 96) 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z4068,Z999,Z999⟩,(R u50 Z1699 50),Z2427⟩,⟨⟨Z501,Z3550,Z501,Z501⟩,(R u71 Z1155 71),Z1851,Z2657⟩,⟨⟨(R u6 Z653 6),Z3910,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1377,(R Z2033 u48 48),Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 (R u122 Z3091 122) 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z897 u114 114),Z4009,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u32 Z1539 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3359,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z4088,Z1043,Z1043⟩,Z1754,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z530,Z3661,Z530,Z530⟩,(R Z1210 u96 96),(R Z1900 u69 69),Z2683⟩,⟨⟨(R u7 Z694 7),Z3932,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1395,(R u57 (R u42 Z2074 42) 57),Z2813⟩⟩,⟨⟨⟨Z187,(R u128 (R u122 Z3197 122) 128),Z187,Z187⟩,⟨Z931,Z4028,Z931,Z931⟩,Z1578,Z2371⟩,⟨⟨(R u65 Z399 65),Z3417,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z4129,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1784,(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨Z576,Z3754,Z576,Z576⟩,Z1275,(R u70 Z1944 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z729 71),Z3949,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1440,Z2181,Z2836⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z3247 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z975 u148 148),Z4047,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R Z2407 u48 48)⟩,⟨⟨Z459,Z3491,Z459,Z459⟩,⟨(R u7 Z1120 7),Z4153,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1824 u44 44) u164 164),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z616,Z3868,Z616,Z616⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1978 7),Z2755⟩,⟨⟨(R u1 Z795 1),Z3971,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,Z2255,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2908,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z858 50),Z3995,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1516,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z4073,Z1003,Z1003⟩,(R u50 (R u42 Z1707 42) 50),(R u128 Z2464 128)⟩,⟨⟨Z507,Z3559,Z507,Z507⟩,(R u32 Z1168 32),(R Z1874 u5 5),(R u50 Z2661 50)⟩,⟨⟨(R u70 Z667 70),Z3916,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1381 32),Z2043,Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3096 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z4013,Z903,Z903⟩,(R u32 Z1544 32),(R u42 Z2336 42)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3376,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),(R Z4105 u48 48),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1763,(R u57 Z2502 57)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3670,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1223 57),(R u6 Z1914 6),Z2693⟩,⟨⟨(R u7 Z701 7),Z3936,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1409,(R u57 Z2081 57),Z2818⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 Z3201 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z4032,Z939,Z939⟩,(R Z1583 u96 96),(R Z2380 u106 106)⟩,⟨⟨Z424,Z3427,Z424,Z424⟩,⟨(R u70 Z1091 70),Z4134,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1795,Z2594⟩,⟨⟨Z580,Z3811,Z580,Z580⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1951 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z739,Z3955,Z739,Z739⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2840⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3292 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z4053,Z980,Z980⟩,(R u1 Z1653 1),Z2412⟩,⟨⟨Z477,Z3501,Z477,Z477⟩,⟨(R u7 Z1127 7),Z4157,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1831,(R Z2645 u123 123)⟩,⟨⟨Z625,Z3898,Z625,Z625⟩,Z1353,(R u71 Z1994 71),(R u50 Z2759 50)⟩,⟨⟨(R u1 Z804 1),Z3975,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1485 32),Z2259,Z2863⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,(R Z3999 u48 48),Z872,Z872⟩,(R Z1530 u96 96),Z2306⟩,⟨⟨(R u71 Z311 71),Z3322,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z4078,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1743 u106 106) u114 114),Z2474⟩,⟨⟨Z516,Z3606,Z516,Z516⟩,Z1176,Z1881,Z2665⟩,⟨⟨(R u70 Z674 70),Z3922,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1386 32),Z2051,(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z4017,Z916,Z916⟩,Z1552,(R u42 Z2348 42)⟩,⟨⟨(R u1 Z376 1),Z3384,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z4110,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1772,(R u50 Z2545 50)⟩,⟨⟨Z557,Z3696,Z557,Z557⟩,(R u57 Z1231 57),(R u6 Z1921 6),(R Z2699 u114 114)⟩,⟨⟨(R Z709 u143 143),Z3941,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1421,(R u42 Z2126 42),Z2823⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3231,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z951,Z4038,Z951,Z951⟩,(R u32 Z1590 32),Z2394⟩,⟨⟨Z433,Z3446,Z433,Z433⟩,⟨(R u70 Z1100 70),Z4138,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1799,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z3818,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u122 Z1308 122),(R u7 Z1965 7),Z2742⟩,⟨⟨Z766,Z3961,Z766,Z766⟩,Z1457,Z2205,Z2845⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 Z3298 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z984,Z4058,Z984,Z984⟩,(R u65 Z1670 65),Z2416⟩,⟨⟨Z484,Z3519,Z484,Z484⟩,⟨(R u71 Z1139 71),Z4161,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1837,(R u50 Z2649 50)⟩,⟨⟨(R u6 Z635 6),Z3902,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1369 u89 89),(R u71 Z2002 71),(R u50 Z2764 50)⟩,⟨⟨(R Z814 u145 145),Z3979,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1491,Z2269,(R (R Z2883 u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474881 ok2474881)
