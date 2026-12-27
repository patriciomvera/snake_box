import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2434507 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 125359358771296) (lf 286739) (lf 286739)) (lf 3020251173) (lf 119311039013061) (lf 7449960523)) (node (lf 117110136316053) (lf 11289668610479358230546) (lf 12396716465226540220488) (lf 811059)) (node (lf 12684894365) (lf 855787295844155546) (lf 1810525) (lf 3227941)) (node (lf 55528894341157) (lf 141300197744829) (lf 141302345490593) (lf 138548666662936))) (node (node (lf 630813) (lf 7449485359) (lf 120410282221763) (lf 7181475885)) (node (lf 252219172996677640) (lf 103366241058964) (lf 6107586627) (lf 7382745150)) (node (lf 10671579287) (lf 68723839311901) (lf 68725718556701) (lf 3309881)) (node (lf 1026919682631049378) (lf 6644359235) (lf 876643) (lf 116560312827956))) (node (node (lf 1543675923) (lf 16040583343) (lf 630853) (lf 925807)) (node (lf 50031738740763) (lf 3825639449) (lf 118761551593620) (lf 3293443)) (node (lf 106113677910173) (lf 139101174472861) (lf 139103053717709) (lf 3342667)) (node (lf 3837174995301750325256) (lf 117111478853827) (lf 127558718357668) (lf 109964048269376))) (node (node (lf 46732801122323) (lf 132503030849705) (lf 7449862223) (lf 131407344681134)) (node (lf 1286173) (lf 864792845361676440) (lf 52232909905947) (lf 3293455)) (node (lf 3422855203) (lf 12953575611) (lf 122610177917086) (lf 3285391)) (node (lf 10994520702001000833058) (lf 5302198343) (lf 7584161893) (lf 1736788)))) (node (node (node (node (lf 1335443) (lf 128658162139236) (lf 1335443) (lf 1335443)) (lf 499757) (lf 128107668971721) (lf 495454789460115498)) (node (lf 954862087519248530) (lf 33538930286613) (lf 132506252353743) (lf 8389369917)) (node (lf 14832607389) (lf 35738222026805) (lf 53332555816989) (lf 3309863)) (node (lf 99517145063587) (lf 7121298999747529801888) (lf 123709622460577) (lf 109962437656616))) (node (node (lf 1679517) (lf 4228243495) (lf 129206509461699) (lf 7584129101)) (node (lf 119307280507017) (lf 1515671) (lf 51132995624981) (lf 141303419248833)) (node (lf 14966579351) (lf 106115557187757) (lf 139103322218715) (lf 3309887)) (node (lf 3154436131) (lf 1613893) (lf 7181459491) (lf 128654940913716))) (node (node (lf 1812127763) (lf 62125695688745) (lf 14832738507) (lf 909419)) (node (lf 87421711769747) (lf 3825541145) (lf 123709622493337) (lf 3211529)) (node (lf 123708011454623) (lf 9298023808194401697964) (lf 1826911) (lf 3277149)) (node (lf 128104447402149) (lf 125908377182403) (lf 57181181886502) (lf 123158187999296))) (node (node (lf 46732801187861) (lf 132504104607917) (lf 14966972619) (lf 141303419363561)) (node (lf 6241361947) (lf 34638576115755) (lf 414381199000682522) (lf 3227925)) (node (lf 6644129827) (lf 12953575583) (lf 53332689952801) (lf 92369177608216)) (node (lf 102815948431523) (lf 13826064583) (lf 7584161833) (lf 128657088397396)))) (node (node (node (node (lf 40134926082057) (lf 138554169589866) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 8560262142083443769480) (lf 130857655943338)) (node (lf 10268893331) (lf 252230719546621972) (lf 132506252353737) (lf 17181941948)) (node (lf 4228128799) (lf 33539064504349) (lf 68725718605901) (lf 3260715)) (node (lf 125906229436579) (lf 9445602264933327044768) (lf 9445746397716005191840) (lf 123156577386536))) (node (node (lf 647199) (lf 11879702695) (lf 1053955576194228418) (lf 8389435469)) (node (lf 119309428007061) (lf 1368215) (lf 50583239802900) (lf 141303352131776)) (node (lf 35736342749209) (lf 103916399665309) (lf 121510733455517) (lf 3227973)) (node (lf 11745435815) (lf 55531042021443) (lf 6778560549) (lf 109963645616186))) (node (node (lf 10134659219) (lf 62126769446957) (lf 990906280989769924) (lf 7449960495)) (node (lf 120407060603027) (lf 12416622745) (lf 123159866671256) (lf 3244301)) (node (lf 123708011454617) (lf 9298023808193998979228) (lf 6376087631) (lf 3277151)) (node (lf 128105521225897) (lf 125908377247941) (lf 7584161893) (lf 138551351017536))) (node (node (lf 86321931657363) (lf 1080969475564880044) (lf 16040845519) (lf 141303419314385)) (node (lf 4093878293) (lf 270248416591036442) (lf 121510733373595) (lf 3195163)) (node (lf 93469629776035) (lf 1581121) (lf 53332622835744) (lf 109961363914776)) (node (lf 129204361715875) (lf 44535120453641) (lf 132506789388457) (lf 1835104)))) (node (node (node (lf 11275534473) (lf 1433647) (lf 12175328513094859710530) (lf 7584178253)) (node (lf 1253401) (lf 103915996881045) (lf 1080987069898653896) (lf 7449862207)) (node (lf 6375858207) (lf 35738221977645) (lf 53332555767837) (lf 3309873)) (node (lf 125906229502117) (lf 5570601027) (lf 827491) (lf 138549740404776))) (node (node (lf 1695903) (lf 12819226795) (lf 5436448837) (lf 13429788190295175299116)) (node (lf 7969822190145161576584) (lf 35737953542169) (lf 121510330671253) (lf 3219847)) (node (lf 53330676293661) (lf 106115557138605) (lf 139103322218709) (lf 3227975)) (node (lf 57727649128487) (lf 11953868503918762827842) (lf 15571132580) (lf 125356808634426))) (node (node (lf 1220629) (lf 11216124835161333678124) (lf 6375989323) (lf 132507192090799)) (node (lf 120409073901723) (lf 106115288703145) (lf 52233044189211) (lf 3162383)) (node (lf 1008911880453062808) (lf 4362592287) (lf 123710025195679) (lf 3195245)) (node (lf 8560118009301034123400) (lf 1026937276964839618) (lf 7584161865) (lf 125357748158536))) (node (node (lf 117108525670547) (lf 3557187619) (lf 53331750395977) (lf 1085498367650955440)) (node (lf 10537361557) (lf 103916399583387) (lf 122060556427418) (lf 3211553)) (node (lf 55528894275619) (lf 292768064666533936) (lf 141302345490649) (lf 123155503644696)) (node (lf 1053937981860438178) (lf 468418346611146760) (lf 131957033566376) (lf 2064508))))) (node (node (node (node (node (lf 548883) (lf 128657893703776) (lf 548883) (lf 548883)) (lf 368683) (lf 128107132035269) (lf 7449960491)) (node (lf 117110136348821) (lf 1482805) (lf 12396716473473078771788) (lf 679987)) (node (lf 14832378013) (lf 103366643761306) (lf 53332555817045) (lf 3309861)) (node (lf 10773132750418941878306) (lf 106115557105825) (lf 141302345474257) (lf 98967321215016))) (node (node (lf 630829) (lf 3154468903) (lf 129206375243971) (lf 8389484621)) (node (lf 88520954929301) (lf 846777897163456660) (lf 6107586579) (lf 141304224686305)) (node (lf 12819095707) (lf 68723570810909) (lf 105180088500219139439820828) (lf 3277117)) (node (lf 1368103) (lf 13356277955) (lf 811075) (lf 1474612))) (node (node (lf 1812111379) (lf 8781505959783715651750) (lf 761933) (lf 7584210991)) (node (lf 50031738707987) (lf 35737953443865) (lf 120960574849172) (lf 3326211)) (node (lf 123705863954589) (lf 139100905971885) (lf 139103053717661) (lf 3178833)) (node (lf 3837174995301750308872) (lf 125907571876035) (lf 7449665575) (lf 116561118134336))) (node (node (lf 29139004497941) (lf 132504104607919) (lf 14027448523) (lf 1974385)) (node (lf 2214830107) (lf 1531963) (lf 423388948615282762) (lf 3326223)) (node (lf 6644080675) (lf 106115691405487) (lf 1843297) (lf 3252619)) (node (lf 10994736874783114616866) (lf 1468216364308684866) (lf 7047258185) (lf 119860995244116)))) (node (node (node (node (lf 1597587) (lf 131956697071716) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 7969930299079227113608) (lf 131407411765419)) (node (lf 1237015) (lf 33538661720085) (lf 123709085556937) (lf 8389361724)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 51133398294605) (lf 3162411)) (node (lf 125905424130211) (lf 9445602264933595545776) (lf 141302345441441) (lf 116559507521576))) (node (node (lf 1679533) (lf 7449468967) (lf 129207314800843) (lf 7584129069)) (node (lf 101715631349909) (lf 12819161239) (lf 46734814781461) (lf 141304157569248)) (node (lf 14966841503) (lf 106115557187741) (lf 123709890977949) (lf 3350935)) (node (lf 1324083581899038754) (lf 46734143692867) (lf 1876069) (lf 131953475846196))) (node (node (lf 3422740499) (lf 62126769446959) (lf 14027432133) (lf 7449960527)) (node (lf 102815008792731) (lf 11511056563710483300376) (lf 119311307448473) (lf 3227913)) (node (lf 106113677893785) (lf 9298023808194401697948) (lf 6510338139) (lf 3342685)) (node (lf 128104984289447) (lf 117111747322053) (lf 60480119423014) (lf 125357211287616))) (node (node (lf 10182836931263069331474) (lf 132504104607913) (lf 16040714443) (lf 132507192074449)) (node (lf 2214830101) (lf 279256166205636650) (lf 423388398255423514) (lf 3277077)) (node (lf 11208532131) (lf 12819325103) (lf 53332622934096) (lf 98966247473176)) (node (lf 129204227498147) (lf 13826056386) (lf 62129453998121) (lf 131955623329876)))) (node (node (node (node (lf 145138219417609) (lf 138554572243056) (lf 145138219417609) (lf 145138219417609)) (lf 12685025453) (lf 8560262142083443753096) (lf 15772237994)) (node (lf 10671562903) (lf 270245118056103956) (lf 1008921229322191048) (lf 140754468700348)) (node (lf 6375612447) (lf 68723570860085) (lf 68725718605853) (lf 3309867)) (node (lf 99517413531813) (lf 9445602263833815416992) (lf 9445746397716005126304) (lf 125355600674856))) (node (node (lf 647215) (lf 12819243183) (lf 1679437) (lf 8389435437)) (node (lf 6789122479188201341064) (lf 104465954029718) (lf 46734747664404) (lf 3162371)) (node (lf 53330676293663) (lf 139100906021045) (lf 139103053766861) (lf 3342661)) (node (lf 11745419427) (lf 46734412161093) (lf 468429893160960036) (lf 116560715481146))) (node (node (lf 10403094675) (lf 62126769446953) (lf 1695823) (lf 909391)) (node (lf 120409073885339) (lf 12953526441) (lf 119311240331416) (lf 3260685)) (node (lf 864779649745649816) (lf 1564735) (lf 6376087583) (lf 3318163)) (node (lf 6789194545579406164104) (lf 954875284611965122) (lf 860261) (lf 116561655005256))) (node (node (lf 99516071190675) (lf 1080969475564880040) (lf 8781650092566125297862) (lf 141303419314353)) (node (lf 6241361941) (lf 279255615845777434) (lf 122610245001371) (lf 3244315)) (node (lf 1351717) (lf 35738356260897) (lf 53332488618016) (lf 116558433779736)) (node (lf 129205167055019) (lf 468418346611163204) (lf 128108474212521) (lf 1867876)))) (node (node (node (lf 13423018121) (lf 3288719403) (lf 113813212455107) (lf 7584178221)) (node (lf 18143619751945) (lf 103366442524836) (lf 6107603027) (lf 901214)) (node (lf 10805829787) (lf 35738221977629) (lf 68725987057741) (lf 3162419)) (node (lf 810742502202319010) (lf 6644342851) (lf 7181475939) (lf 102266661453876))) (node (node (lf 1695919) (lf 16040452267) (lf 6241787981) (lf 1957999)) (node (lf 7969822190145161560200) (lf 4362543157) (lf 120960776315076) (lf 3227907)) (node (lf 53330676293657) (lf 106115557138589) (lf 123709890928797) (lf 3342663)) (node (lf 2066251531580122365960) (lf 11953940561512800755778) (lf 127558718357668) (lf 128655343566906))) (node (node (lf 29138736029715) (lf 97318524526761) (lf 7449731147) (lf 131957436268750)) (node (lf 120409073868947) (lf 106115288703129) (lf 51133398278219) (lf 3211535)) (node (lf 1335331) (lf 4228341807) (lf 123160269373646) (lf 3244397)) (node (lf 8560118009301034107016) (lf 1026937276964864197) (lf 860233) (lf 128656283091016))) (node (node (lf 117110136283283) (lf 3557187603) (lf 62128917192781) (lf 1153054011731607728)) (node (lf 12684861595) (lf 105015911211163) (lf 999920078253801626) (lf 3277089)) (node (lf 29140078370853) (lf 292768064666533920) (lf 123710025179297) (lf 125354526933016)) (node (lf 1053944579064430763) (lf 119310502125765) (lf 128108407095464) (lf 123159932829786))))) (node (node (node (node (node (lf 548899) (lf 131956428636256) (lf 548899) (lf 548899)) (lf 401453) (lf 128107668906181) (lf 7181459531)) (node (lf 810733705035423890) (lf 33538661834773) (lf 114912858317001) (lf 6577340466)) (node (lf 12684861589) (lf 104466155389082) (lf 53332555817037) (lf 3211559)) (node (lf 10773348923201055662114) (lf 141300197728433) (lf 123709890896033) (lf 102265856147496))) (node (node (lf 147339658756124) (lf 4228243499) (lf 129207314784459) (lf 8389484589)) (node (lf 119307280507029) (lf 1564857) (lf 12470404363979179180050) (lf 141304224686273)) (node (lf 14966579355) (lf 95507501207548606221221916) (lf 123709890978005) (lf 3211583)) (node (lf 2751782947) (lf 13624713411) (lf 811043) (lf 123157382692916))) (node (node (lf 3422724115) (lf 1450033) (lf 14027432139) (lf 7584211023)) (node (lf 10404224882845128286226) (lf 4362543145) (lf 990910679573102740) (lf 3350935)) (node (lf 106113677910169) (lf 139100905971869) (lf 8265136760400524181660) (lf 3342673)) (node (lf 97318121824421) (lf 117111747289283) (lf 60480119652422) (lf 1572928))) (node (node (lf 46731190542357) (lf 106114751766697) (lf 14966989007) (lf 7584211025)) (node (lf 1946378261) (lf 34638710399027) (lf 423388948615282714) (lf 3178773)) (node (lf 2886000675) (lf 106115691405471) (lf 53332690051153) (lf 3187075)) (node (lf 102816082665643) (lf 113812943986883) (lf 7047258153) (lf 123159530176596)))) (node (node (node (node (lf 1597603) (lf 138553766936676) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 8560226109437932765320) (lf 15973834954)) (node (lf 152834129715218) (lf 270246767524986916) (lf 132505178579145) (lf 141304224522429)) (node (lf 1302559) (lf 68723839311931) (lf 68725718605909) (lf 3195179)) (node (lf 99517413499043) (lf 9445602264933595545760) (lf 9445746397716005191888) (lf 1376296))) (node (node (lf 13691617436) (lf 7449600047) (lf 129207314768067) (lf 8389533773)) (node (lf 119307817394325) (lf 1564839) (lf 51132995510293) (lf 141304157569216)) (node (lf 8191210140627843104918) (lf 139101174472891) (lf 121510733455565) (lf 3178821)) (node (lf 96218610196643) (lf 55530236715075) (lf 6778806341) (lf 138550545711156))) (node (node (lf 3422773267) (lf 35737416605737) (lf 14832771277) (lf 7449960495)) (node (lf 120407194837147) (lf 12953526453) (lf 123709622395033) (lf 3178765)) (node (lf 123705863938201) (lf 9298023808194401632412) (lf 6510338127) (lf 3162463)) (node (lf 128104984289445) (lf 125907840344261) (lf 60479716769830) (lf 128655746220096))) (node (node (lf 10182981046451145187346) (lf 864788446912544936) (lf 14966972615) (lf 132507192074417)) (node (lf 4093911069) (lf 279256166205636634) (lf 122610379350219) (lf 3277079)) (node (lf 11476967587) (lf 12819325087) (lf 53332622934048) (lf 102264782405656)) (node (lf 129205167038635) (lf 1646665) (lf 7047028777) (lf 138552693194836)))) (node (node (node (lf 145140366901257) (lf 12684992677) (lf 1663051) (lf 7584178277)) (node (lf 10671546515) (lf 270246767524872212) (lf 1080978823360118984) (lf 16980345020)) (node (lf 4228112411) (lf 68723570860077) (lf 53332555767885) (lf 3178801)) (node (lf 125905692598437) (lf 4765294659) (lf 9445746397715736690848) (lf 128654135607336))) (node (node (lf 148439304618014) (lf 16040468655) (lf 5167996997) (lf 13429734147099646853164)) (node (lf 7969714099905612644488) (lf 1515577) (lf 50583239688212) (lf 3187075)) (node (lf 35736342732825) (lf 139100906021037) (lf 139103053766813) (lf 3162439)) (node (lf 95668787273890) (lf 55531042054213) (lf 128108474179749) (lf 1523770))) (node (node (lf 10403111059) (lf 11215908654132681343016) (lf 6376005711) (lf 909359)) (node (lf 102815008776339) (lf 12953526425) (lf 123159866572952) (lf 3293453)) (node (lf 1008894837821505688) (lf 4362592315) (lf 12913153249393756454942) (lf 3342687)) (node (lf 8560118009301034123428) (lf 1026932878649893058) (lf 7047258153) (lf 1638472))) (node (node (lf 117108257235091) (lf 1080969475564863656) (lf 53331750412361) (lf 1153054011731804368)) (node (lf 6241624093) (lf 105016045559979) (lf 122060556427466) (lf 3277083)) (node (lf 29139809902627) (lf 35738356162593) (lf 141302345490653) (lf 1245208)) (node (lf 129205167022243) (lf 468414498119122952) (lf 132506789159081) (lf 1917034)))) (node (node (node (lf 13423149193) (lf 3288719399) (lf 120410416455883) (lf 8389484645)) (node (lf 252219172996694036) (lf 103366442524820) (lf 5704933443) (lf 901182)) (node (lf 10805829783) (lf 68723839311925) (lf 68725987057693) (lf 3195187)) (node (lf 1026915284316102818) (lf 5033746499) (lf 6778806339) (lf 105565196386356))) (node (node (lf 13825851550) (lf 12819226791) (lf 663629) (lf 7584211051)) (node (lf 1269787) (lf 31339638497305) (lf 990910679573102740) (lf 3252619)) (node (lf 10625612834976808796184) (lf 139101174472885) (lf 139103322218701) (lf 3162443)) (node (lf 3837174995301750325284) (lf 11953940565911115702338) (lf 127558718357668) (lf 131953878499386))) (node (node (lf 46730922074131) (lf 106114751783085) (lf 6375989319) (lf 131957436268718)) (node (lf 837756402579759250) (lf 101716973658265) (lf 51133398278171) (lf 3244303)) (node (lf 2617548835) (lf 4228341791) (lf 123160269373598) (lf 3309933)) (node (lf 1400875) (lf 1630279) (lf 860201) (lf 131954818023496))) (node (node (lf 99516339658901) (lf 3959840803) (lf 62128917192777) (lf 1153054011328954544)) (node (lf 14832345243) (lf 104466222637226) (lf 120960977551514) (lf 3293473)) (node (lf 55528357437477) (lf 292768064398032928) (lf 141302345490641) (lf 128653061865496)) (node (lf 1053944579064422562) (lf 128106595147973) (lf 131957033337000) (lf 131956025983066))))) (node (node (node (node (node (lf 141841429446674) (lf 138553498501216) (lf 141841429446674) (lf 141841429446674)) (lf 368677) (lf 128106595131529) (lf 7181459499)) (node (lf 954848893111279762) (lf 29140480991253) (lf 132505178595529) (lf 2072701)) (node (lf 14832345237) (lf 1548349) (lf 68725987057755) (lf 3227943)) (node (lf 95119098552483) (lf 141300197728417) (lf 141302345441489) (lf 105564391079976))) (node (node (lf 1417373) (lf 7449468971) (lf 120410416439491) (lf 8389533797)) (node (lf 119307817394327) (lf 1515687) (lf 1744981) (lf 141304224555201)) (node (lf 12819095703) (lf 106115557187765) (lf 123709890977997) (lf 3277119)) (node (lf 3154452519) (lf 111063963566275) (lf 7181459523) (lf 125356405981236))) (node (node (lf 5570207763) (lf 35737416622121) (lf 13758980293) (lf 7584210991)) (node (lf 10404368998033204142098) (lf 4362543129) (lf 123709622493385) (lf 3178761)) (node (lf 123705863954585) (lf 7084401006900703232156) (lf 9298167940976408625308) (lf 3277139)) (node (lf 92919941079177) (lf 125907840311491) (lf 60480119652390) (lf 119859653066816))) (node (node (lf 46732801155093) (lf 132503030833321) (lf 16040730831) (lf 508967238012370992)) (node (lf 4093878299) (lf 34638710399019) (lf 423388948615217178) (lf 3195157)) (node (lf 3422871587) (lf 12953575599) (lf 53332690051105) (lf 3219847)) (node (lf 129204361732267) (lf 13423403202) (lf 7584161865) (lf 125358553464916)))) (node (node (node (node (lf 13020446866) (lf 131957099724906) (lf 13020446866) (lf 13020446866)) (lf 12684992683) (lf 8560262138234951729288) (lf 15973834922)) (node (lf 87421443301523) (lf 270246767524986900) (lf 132506252353741) (lf 17181941980)) (node (lf 2214846491) (lf 33539064504365) (lf 51133398294557) (lf 3244331)) (node (lf 125905692565667) (lf 9445602264933595480224) (lf 8302034753247350751392) (lf 119858042454056))) (node (node (lf 385055) (lf 11879702699) (lf 981897982156300482) (lf 8389533741)) (node (lf 119307280490633) (lf 1564823) (lf 50583239802948) (lf 141304157438144)) (node (lf 1318945) (lf 103916399665325) (lf 139103053766869) (lf 3195205)) (node (lf 11342766243) (lf 46734412128323) (lf 6778806309) (lf 105565599039546))) (node (node (lf 5570256915) (lf 62125695672361) (lf 14832738501) (lf 7449960527)) (node (lf 102814874558611) (lf 12416622761) (lf 123159866671304) (lf 3195149)) (node (lf 123708011454621) (lf 9298010295745849426076) (lf 6510338079) (lf 3211615)) (node (lf 128105521160357) (lf 125908377215173) (lf 1908841) (lf 131954281152576))) (node (node (lf 10182981059645553156114) (lf 1080961229026328744) (lf 16040714439) (lf 132507191877809)) (node (lf 6241394717) (lf 279256166205571098) (lf 122610379350171) (lf 3162395)) (node (lf 11476983971) (lf 864796144299262110) (lf 436900847076114464) (lf 105563317338136)) (node (lf 102816082649251) (lf 44535120453701) (lf 132506789388489) (lf 1785946)))) (node (node (node (lf 110512261243017) (lf 846773498580123812) (lf 12175256455500821782594) (lf 8389533803)) (node (lf 86871620378770) (lf 103916265447573) (lf 1080987069898670284) (lf 140754468700348)) (node (lf 6375596059) (lf 68723570860061) (lf 68725987057749) (lf 3211569)) (node (lf 125906229469349) (lf 5033730115) (lf 9445746396616225063072) (lf 131952670539816))) (node (node (lf 1433759) (lf 11745452199) (lf 630859) (lf 13429788193594112835628)) (node (lf 7969822186296669536392) (lf 35737953542185) (lf 119311307415701) (lf 3195139)) (node (lf 53328528777241) (lf 139100906021021) (lf 123709890928845) (lf 3211591)) (node (lf 1384489) (lf 55531042086981) (lf 15571132612) (lf 123157785346106))) (node (node (lf 84672462880915) (lf 11216124826914795126824) (lf 7449747535) (lf 132507192090831)) (node (lf 120407194820755) (lf 12416524441) (lf 1794139) (lf 3326221)) (node (lf 1008911880453079196) (lf 4362592303) (lf 123710025195727) (lf 3178861)) (node (lf 8560118005452542083208) (lf 1026937276696404162) (lf 925801) (lf 123158724870216))) (node (node (lf 99516339626131) (lf 3959857203) (lf 62128917192783) (lf 1153054011731804336)) (node (lf 10805813403) (lf 105016045559963) (lf 999920078253801626) (lf 3178785)) (node (lf 55528088969251) (lf 35738221944865) (lf 123710025179345) (lf 119856968712216)) (node (lf 837765199746654370) (lf 468418346611163144) (lf 131957033566408) (lf 1966192)))) (node (node (node (lf 368669) (lf 4228259887) (lf 129206509478091) (lf 7181475917)) (node (lf 252219172996694024) (lf 101167217803412) (lf 5704933395) (lf 770110)) (node (lf 14966595743) (lf 68723839311917) (lf 68725718556749) (lf 3178809)) (node (lf 1026919682362613922) (lf 5570617411) (lf 6778806307) (lf 109963242962996))) (node (node (lf 1204243) (lf 16040452263) (lf 6241755205) (lf 7584211051)) (node (lf 50031738724379) (lf 3825639465) (lf 120960776315028) (lf 3260675)) (node (lf 10625756950164884652056) (lf 139101174472877) (lf 139103322218653) (lf 3195211)) (node (lf 3837174991453258285064) (lf 112713432342723) (lf 15369535652) (lf 138550948364346))) (node (node (lf 46731190509587) (lf 106114751783081) (lf 7449731143) (lf 131957436039342)) (node (lf 981886983952629915) (lf 106115288604825) (lf 52232909905995) (lf 3260687)) (node (lf 2885984291) (lf 11732417495893935505438) (lf 123160269275294) (lf 3342701)) (node (lf 58827831861283) (lf 4899528771) (lf 7047028777) (lf 138551887888456))) (node (node (lf 117108525703317) (lf 3959840787) (lf 12396644407632502292552) (lf 811091)) (node (lf 10805813397) (lf 104466222637210) (lf 122060489179290) (lf 3178789)) (node (lf 55528894308389) (lf 292766964886405152) (lf 123710025113761) (lf 131951596797976)) (node (lf 1417261) (lf 128107668906183) (lf 1925227) (lf 138553095848026))))))
set_option maxRecDepth 524288 in
private def p2434507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126c281856b0ada115c36986fb027a038c27249938de2209a4c8c56d11321454383498f931e0b1415d8782931f1e1c15f879c931b0d543e2498b8fe2152c3f7447788f611dc38344018802101433c498981060cec14e4987847608fc0b8498583ea183a4c1c4690c1926062368469074d23be2d088ee919f049406e487d90fa203c30e880a914711c432f855d806e157a2adc55d0072156a43ec6170c4e20223b3c20b0c1d1d4e00487528ecb243431387a68ec7183c3b0c5bf0e5705b4395475982fe214a3a9c07b0e8f0a7c14e821503391cfe09d82c306fd1cae106819a8e3b1a9c46745d18ba2228a38dc36110f900963958024800f1cac00340358ea600d2360c7530d811bf63a986fc8da71d8436946c38ec21b0a35fc7610d7d1aee3b186ba8e031d8c38046e98ec61ba2365c7630d950a063b382808e1b1d9c3ac470b8ece1cfa373c7670e191b863b386e68daf1d9436b46df8eca1c2a252c74709490a0638e82808daf1c6c14040358dc200d2369c6df0069009636b80248da31b4401246c38da60092003c6c3000d1b0636080068d7f1afc00346bb8d76001a4bfc6a5118d24c62cc893091c70ae447145cd8b4217320d0c20d0341249e223892692fb04ec15c837a90f71a9443d497b802e02e24bcc42b09e925de215861292eb164c2c6815109a525ce33b84670cf925c600b841092df10ac239496d802e02ea4b5c19503b525a639e841692cf03dc1c646db92b2193c367c0350db61d9c36786250c4600924b2c3c3074d258e30684470b6d258602d809c92bf07b417e495d81e61a2a36cc6d90069256e22785be877b0fdc1fc83950779256628e895786461a2a4aac54f0d3d018e0318323051d254e079828e8dab00943a986d492a3141c3f1494f8b321f9a4a6c26b0bea19da35bc6b7000d1cc63b18730929707cc17e472f8ece1cba0d0c16d0341252600b80b2928f083417e4945879a17022ddc18b0b75250e324869a905f12044178034928307d417e493f878616da0aac11b01ee055249bc7eb126e1fb2439c2d3064e21ca49ec3cd0b6d24ee11b860e9273095401a86d90e291cd63b28734926f189c3f3491f8a3a247c345484986da21222a1c23b03f114fe2a18541005914f629e853f005924d6014802b068d24ce095836e9263174c2e4492f853e0a6c0828086925b1eec18687cc9257084c1a34929846619ea36cc7650db1249e1d28430924b09dc146492383ea184a47dc3dd11f52486334860c923f03b42b6491d832e16fa47dc8fb0c19246e16f8388923318ec34e49178c82244a48ac5ef1039244e2a5869a92230d5434e46dd8dba00d2487c6a50cf523ce00580db11e52436189868a9217197c3064909810202ea483c3530d3d2416320869a8c7b18f42d085c4920718ec34d490180ce0a4247fc3070d1523f609d856c91f718ec2e248f98c7e1a6a47bc5e3109d23d6183869491e710c427f48f18c921712477c6490b8d23b6166839291d7152427a48e9893a127c41948e780b20a7a472c52f0d1d238e09a806301391ade3b386b6907704e4383c83b00691af601a86dd0d7a1c1c0d548e18c1210dc20b48df80c60a3a46ec2bb04ee0c2414646cd8d9a009246dc5490b251ad613d86b38d6a1aca46cc0670961235e18e868a91ab019c147473d8eca1cf21a5c3a5088e0f621a4c34b004e0d22469c6a510f31a4443c886491a3123c33e486586822192467c8cf0a7a1a3a467c68f0d2214fc43248cd909610ba465c44f07a5232622783d8918f1a3c348833f107d231615e8011014120fe29a883e918713342ca48c1867a0a7245fc26b071522f60c585b8917708540164727806a0d7c36f87610e4d22e61a1869090d3065c434445788aa115a436c2d910d922de29c868e8e9b1d943a648b584be0e22459c32705351b8e16c826b07111b1601a86c50dc522c618982ec915f036c27f48ad8d0612ca455c6530d3522a61998694914f00b4452c3d10b7d228e32088a18b32171244fc5990b9122762cc86410ba2171a44dc23d007922662a6857108af115c34d4897892217d433e45cd8c92173244ac3cb09751bbe3b286ee91271a7c230869c912300d406386db0de31d9c378488f88360e9a446c6450d35222e135839091130ccc17f4887832e17cc2dc48858b42171a441c6a30d1d22061e8802c90ff0c34345487d865a0bfa43dc32d0d2121e62a0868e90ef152434f48758a961a7a439c197053521c6199869090df065c2dc486d84d60e4a435c52509f121a62f885b890cf0cdc34a4865867e00b2431c3cf0b812186320869c90bf141c345485d87c2171242dc5990b6521663b187068e731d8c39c48578b421a1242ac3dd0b891c4637a87610e21214e13b831305192146227802c909f0ed42d9484d867200b2425c4490d1d212623782410079211e2cd860890871b34421484581b613e2421c62b0049210603084b09063001c0c08830907f14cc016483d88d6184a41dc6db0d73009435c86ce907318f42e346b38d66001a41bc42d0c2520d60348833800e20c601286b30eca1b32417c6d90eca1d0a416c32705fd20ae1f28427074d20a600380350d6e1d9c36d48278db600d2412c6271009208e1d2860c904305cc2df481f879216fa40ec3cf0b6d206e04084c08b7b065c2de48198bae1eaa40bc5d70fd520562e985d71015) (q (ReplayFast.packedGroup 6 0x9dc1cd8290946f153c2a6835b13f3019c15e827713b20a440ba83ae848f091c3c648918f0e1a943208796848f0304123869f0d360d5437c87ed0f861a9451746f98d3e0d541ad835d13b228d44c842478fc2030437c8a350a9a153c13b89f906120adc1bc82ed048e135c420889093f3135c0ddc2bf13f206ea37cc6f9146b0afc4fa46f9946a008c15f86f8946b0d541ad854d0a9e1fe43e286a50db228d43fb49bb88ee26ea51ac4770dee26ea519c31504060baa4d4c647135128c61ae835b104d030606087a2945b07dc3074a258d3e0d6c1ae868b0ad627fc18a843d0e0d1d26222849281831d240608a2d057e28924a8c51712a128963a480c1144a28b63c88a27945a1e3a512c749018228944dac9b50ff60c4c13b890d14430bb426c869e936b0c4c492817504ee0a3c4d889eb0ff60d6c1ae890d0886144c35c86d5104e1c4c3ae8551136a28844df888d0c6928960608997944a28b451340eb93fe15b436c80eb132d28965168a248207040c05d4a2f8c821faa516c507121928762cc85d50b65284608a8a1c936b010c02382f10d0a08944b047499422135c06089b50f220afc51545238a461b0c3a44a2b862609dc48689530e97110c291874b136200924dac0c1136a28ac3c64a0784ee2494175869d040e281a1f7c3ef00d928ae26b82bf144f09dc189890d12b20bb434f851b0a9e28724daca270f19267628d89b480930d541ad835d04ee0c4c4ce890d12b22494147851b040e016c02486b90d861b3436a869b104e1bd436f875d0db61914063863505e205e40f1499d862624344ac89250a36081c35c899d104d289e06082bf144d28a623a8570933b15344ff84570a3626742b849618c0e078a024c35b06ba09dc2a685670da6209c37a86ed0d72080c17880c700922582513c4d7144b243428d895906b60d7413b8313124a26c450e81750d721b5417888270e2615340f186db0d35288e1e784ba944324944d8817510651be61aa835b06ba26c435c88270a9a1be250fc3c90975287613b89b1051e1b0c0218a1b8dea031a50bc001000a129237cc6f9104e115c09e85709423030450b8a11143309dc18982eb0d3a180c0ee863b0c1e200a50bc0c1142e28443c84a1786b60d7426b8a15857e09dc189890d13b224944fa828f088605d403084a90d9a1b4435d86850dde1b7c2d380c71427078c1784a118a2e24324ffc54d13fd030606087a2941f11dc2b549e78c821eaa02fc6d9104e276c50084b1095e0edc1d886cd00be1ada1d7c6d9104e276c1d78a0109610ebe032805d0d9a0ebc35b49e58e16209a060c0c113ca201c4f388e50fc92836324880293cf1e4446387c906aa1a7c34e82b708c20c244f3811306f5282e402863f100527964f287f89403127424f86b680930124046416f82de07da4fec39b11b927e64d889f502ea0e6c4fe835d06b61a644c849e593ca03044fc88c7131d27e646389f89323280409e8990837709dc148806700c226c44fa869d0d3e153c2a68a0b13f61b6441386c70dee1c5436686f113b604f4063857305e611e423d8165002a09640dd4a0b8442089c11581bb05e606f406385ed0de61b2c00a4a09844208ac0de4a07844e1c1a1cdc69f0a9a153c34e89f502ea09dc1cd817b13b6195441349e789ae279a1cdc841140e1274257839b0d09281e35f86bb0dea1b74063822705e5281634984f9060e02f41764a038db2209c36689db076e12d24fec9f50d361a742a7854d06b627ee36c86dd104e1b344ed83af10821aea4fcc9f90f89279e4fa82770d221a3c183850105da0bac4f38841893e21021d7c49d075e12ba4fcc9fd13f2153c2a683550d3a0c241aa827709ae27ea4fcc2770d3e0d741ad835513ea26c44c88a0113f204f2500c6f70df21b644ed89ff88ae15aa4fec27709ae1e1c1aa83090d3a1a7c2a7854d13f727d414782ed05d601844f34711818e1c440f149f98d220c1c46a49f783d6183a4fac277062227ce034828e93cb03044f287f893e300440e04437886e18224f7c72b0c1d27b600883f893cb23944f249cb82fe166432a89ca93cb1e2c15f89e50a9e1534347883f01c61f0c19f869081c709dc1aa830901c527ae0bf892493d3190440949e7844e2242071c28f05da0de44be837b0086038c123806d0dd21b724f2c8c7139a1f0a4f1c469124d2786328869c93bf142c4cc49dd8c8220124edc5190a2a1ae24ecc2bf136309dc4d844ab852219fc25585b293af141435c49d5893623624e9c49d093e1aca4e8c5151369273e25186ba939b0d5434f49cb8b66272641389c788821ae24e2c441138718dc012875e938317b43ec49bf8b4e26f62508684937704f42b949b9834e069441449b78a0a26d623c856a9367094c1bc49b1861e26be0bd828c919b23344d3c53f0d1d267e407847d0fb523363488215041e16fc3078613079211ac46640c1934e262c3f087ef0f461fc424d85030962139434f80670182267a4cac50311b226524d6c503096126ae0b985b8934f1fe44c5869f06aa269a4d4c2490ccd269e43c87c493430d741ad87068187030c41943ef8dd21b42003c3bb000e1cca1d0c3a1096212bc03083ef087226824d2c2770d09268e30a88129327264c06249a187761cb42d286b2933f0d6c1aa8994933b04f436186fa933714544ccc3b7095d265e37b813c932b) (ReplayFast.packedGroup 6 0x235a553c1f306092a963808184954711742e24aa1863a0de254fc1f9060527ce18d89f2953b1a7c449824695371adc5324a999402209a54bc5010d15193e32786d8952b010c06248bf8d4a1a42391c6a5117d0c96361872306492a4e19382fc95230d744aa4a8f893612c2546c37d01da0de2545c66706ea15ca544c17914012a1e0d8836705652a160c0831905192a0e0f9860e8b5b1a142d684ae950304ac092830094ff274c37f818294fb16742cf86b2823b02ec05b811d02ad29ee1db83b1106529e623484fc94ef020414e4a7586860d1401648518d221a3c1a1834510a122ee348868f0b72042445d49a7866a269a1f5c3a307d529ce17f820f0609088e08d858e83c3088c0b281e094e3094c2f4866694df1a041464a6d823e054a21ac435077120c60bc883094d7167c13c868494d31ae45324a6785b622ca532c45d14c704644134a5780b609ec1474a51897e13040848880942b262442648398b4220e24f5c5b508a126c62a888aa8e971d2c4f5835b06ba294450a474b93d6281c2b182bf121a26c437c874b14aa295c45549eb9322281c4f587f906aa1f14351833f14c314f43474a5f8aa21a6a52ec48f0b2d296e2cc868494b3126c2724a4380a2021245bc6a3116d28e6134867a93d727ac3fc4a138d46290a4f5c6a30d2126460ba878c91230bac100c15f0402078a26cc1630309089e4c8879682eb089c5038a3913d60c4c13b82bf121a18bc1468a490c5a185c0ba88610df209dc18986cd11221b7c26c8a1293d70c4c13b8563057e27ac4ec890d0df2110c36a875d0c6a295c301c2eb0c061a7252bc90d08860afc37c835d06b626842a88a150e95295628885131341294e2fe85b894a314344864a4f87fa0e8c1ea4a4d8a4a12fa520c6150fe9089e113879714821e1c525c35510c129061138a410f3129163a1847e844f291411348c580ce2312524c35b1455291e07f8596948b29043fc4a438a521a3a520c71d140d096631f869c837f070c0df821d04b128e648287f6931b00943a24227857e28f4113898d14721f1251fc3b30a1612ba113c2bf04ee1f3c1aa83091362237414782ed05d6224c34e8175022e010c0728227006a1b4c41386b70e261bd40f189bf018d28f648289cd0f9d28e618489b2946f14a434a4a358c821f3a515c6470d39289e3178a190c5a1b3250cc51d14230c5c34541c1844208ac0e04a0f82760df2503c0490f4527e62d281a50b8d275e1d2844707a9271e27c87510985169e2d386349377256c2df85b90cd217bc41183d2936b126c2574997843e07024b0c52f097d05a60b4896091231b54389831304ee22424cac6271001264631387929123214c508889092fb0f3c26048f58c4e1dea448c2f102ea078a3e3c6330d9903063e384f4809303040248791057e26d426b88910fca28641ae835b1429224625382bf09ae28aa024c0490c730afc3c64049818218e451384d700921a7c449854f12b20c4c486851b140d18e64cb80c081d71d7431c40e386aa0c244be40c18fe21fe4071869b0d3e0d5406080eb11211f1e09284fc8f1f04f436986fa887715c421d856c83771f1c26140eb81c61a7c06081bb0f1e0afc07541bb818206ec15f88df13b21a6c34f864506b60d7423b8a3113fa15aa3a8c0f900a60212075c9d90d36191434f835506b60d7407541bb8f1e1a7a075c0eb0da61be437d8a3681c71fe43c680e3037623d44c5854904ee14bc27c80bd0ea123d64ec898b0582237c29783550a9a1f1451886b908660af23fec7c10d4a1f723c7c3550f1d1f1e02c88f5051d038e0dd87f901c6262c3c682bf0df227642a4850109f202f42a68277141e1d423c7c7f70d4a1f1237cc2771471038e060898b0ff2152429784f909ea02f43c682bf13b215342a784a704ee038c37c875191ea0bb237cc54d0a9e0d6c36986fb0f8a09dc35287f713760c44147805909860e6e22382bd90ca1a520ddc1bb0fe1091e36987510aa906ee060824703761a7c1ae835b06aa0af43c7878b0936265215ec69f06aa0d6c1ae869b07360af44fc87ed0fc61f0c35289d90fd6191446f8a310d7211dc282856a87371a7c1aa869b0df21fb43f187c3057e1a943f5864514622764075850913ad03ae34f835b06ba1a6c32286d30df60d5413b8a3701d60c4414741bb8a96153c2a6878f0ffe1f8c1cd89d9146a06ec1ad835514621b4c3e389db0df61a9409e87fd08ee15ca123c0c1048e271c34f835513221e643c386a5120a1e5a4c8c69f06aa0d6c1ae869b13220af44fc87ed0f86276435287eb0c8a237c4fe882693f31a7c1ad835d115627e24c8c69f06aa0d6c1ae869b04ee26443f687c3057e1a943f586450da61bec4ec8a3714730c444a94a37827a11dc2b849918a321a7c1aa835b06ba27644c849c78f1a28dc4e34a0f946227f622186b8938f1f842a684d713b2276c51881ba873715342a789f906b60e6a0ddc2bf13fa06ea123c2770182091c4e3869f06ba0d6c1aa8a0f0f321e2c3c382c100ce1a943cb89f5051e15ac1878476941f1a7c1aa835b06ba0af451c87ed0f86276435287eb11be283a51cc69f06b60d7451c4a3b82ea0a4251cc9ff13f1271e13b8a370f321e2c1608067096a27d41478309061e1e1c352879710c215344e38a30946f28dc3f048df84ee0c4446f4a37946e135c1cdc067057a))) (q (ReplayFast.packedGroup 6 0x307e19b802c983b00b460dc4250c190d3e014802b069d30662e98b2c982f069c326c64d0b8d29763548a5c982b097c609c3670721304653c892709f9303e2618059051d303633d8675045e082c2f8826c9817126c3f74445877e103422283a697b700b44268bda981307ac30948c38922230a603c27f0d091b260c982a281871b2400940bf817e030a4d9c2c51365301659287f498071eec600c6170f792ffe1e485b697fb006c0e94bfb8e32087a5fcc4c3014a12ea2bac5790aea12ea5fbc09305652fd63fb8bbb0fe52fce18e837a97e30d8417f4bef8af215dc33d4bed84ca07ea5f5c7010da12fa6183885e97cf10b45cb4be5805a0f4425d492f925e021c013819c97c720cc3fc4be1899214ec25f4bdf83220a7a419c8330fe92f760cc85be972315645c8464f8ca2193a5edc07d05392f6628684e897af00ec0168bd504e6085a5eac673042d213619d884c935b126c4d64aa189f213d406989fd884a00b2110c31d15420dec46b8205044203bc4fe495f866a257a5e9c77d058e1f32536c59714da16325e8c6910d1e150453a48338c2e1fda177c2f305de09f413f8317062a20ca5e7c6410fed2f360c4829a964b18743f94a5594922c9452a86458c8a297a52ac35d0c5e295436c8af6964b2924317869f1126154c36c8827164a2bda0f8c1f100792f2e34a83810d1d2f260d785fc978f19c42c84bc586d600f25e1c32b065200b25e0c695177f0cdc5dec33500592eee31387f897731a4419a853e976f18743fa4af18d462bc25dac78d17670b143e24b0f84122c3a5d8c657175f196401e4bad8c1a184c11d865700792eae2e985dd0f252ea61048324974f0604104828c974b14c4296802c974302045d04ba38572295a5d0ca77053e28545cfc21502120d325cec337066a0bdc016883f084a13ea5cdc4bf0986131c1ea453b8a6e14ec0164b998a5a13f25cbc6130c1a08ec0fb4b958a6629d43484b93820e0a72214c00d085207e25c8c425005a14ac5c7c0cd09f120be4898503093619044174b6782422d9a5c6c0ff02a52e2e0958b89824613e25c3c1ed0c1d2e1632487a896bb17d45ae4b7f96fe1eaa5c1c6170f512a5627484e3022e2a525c0c07900ad2dfe30a87a896fb077410b4b7b83462cb234bc8650d2d2de6093805696ef19d43a4c4630e91023e047800e96eb052401e4b738afe19ea026c04d018911b6236889a96e3189c3e54b6f8f7205fc3c24b6d804e151a5b5c7bd16d3189c3dc4b6780aa03724a8c9510fca14343fd4b6588c6111424b4b63869613fc27a80fd089e151a5b0c2390c1d2d7e00b81da96bb005c0ec4b5b847e00f24d1c9a310190e8633f83a08e970a0c3a54175836e05d246ac2c111a9012614180488cbb03e4016465b8cb600ec32e474b836e1d2a4c8c28313212c1620d8b04935f0adc4d7498388e2260a478c5a111e12a1e1698a86886b0e5c21a4169840605a20b7c23702dd2b6e0b68ada96b3189c3e749a393462042568c05515a11a4e196869296af0ea42e04b55801206444974b538e1a209a5a8c6b10d1d20ee099883a969f152c283856a969b0a3414a827b00d9016e02d8290965728ac5954b4b80220b0c0e14b498e560bf2042c009010922362a6888c968f002c06e4b458a9a22aa5a1c08116830b7414f4b3f85b20a6a59ec16d0339215642a840a96770204261421f86f60dfc10f8256967300240b5892e966f0cb434a4b358caa1a741148b2c9667002c0424b31840a08241bf4b2f888610f42b94a298a9a28a2596c5990b8d2cae3238666965303bc1bd490989922422593c5490d352c9628985110d712c8e00480dc96430d4c34e4b1f86420946290868a8497092c12843bb8b5a0eea58ec22106f52c6e0c882a096330d5c32a869c962f021c1504b15863e0de2589c63f12212c4621684f4915b0b0446a806711592c3e1028378961b036c181495d8646257414a4b0b860e0a52584c0db09f928ee13c8a3a960f020425f43eb88220fac2094b05878e183423783a696070d8458080f910592c06166829c95ff041c4658afd8016021a57dc29b15f30cbc198802c9457087c5154af78d1618b418b86cc95eb0bfc1828109041e00b24e7c4a1139d2bce13e8684905f152c48984af076e0ed452c869f13fe15ac08a822d105d2bc6347853d15df0cd4348499389d6138c08a80e913252bb624d8684933b1244263858c88eb26742b5856d08ea03b438342218d3a224c0898221104d2bae24886a90b2d2ba6012875f0c6929e653c84f895cf04e428c856c95cb0414042425184a21c1a571c10901fa0c02570c4cb01692b7e223842e84e3084c1384add83fa085a56dc20d03ed2b66166838a94c70cf445f445588aa298a418c3b7076220c254dc229153506f62cc8ad7141226e441381bd040a1ae2504c1a71412171a56bc17d02ee20ca56ac17904f20a42569c2d305652b460908096959f0c640c08294959b0c84565c5130d152b262a9869e927706d411f893a958f0e341c486730d552b16324869c8b3b0eb42ce85b295870d643834ac18a2e1a2a55fc4f5157b11c430641138222044c34f4abb84f61a1255cc2cf053d0876114821c956f059c0ae828c843b08741bc4ab58ae611542404ab386660a82558c50d0d152abe24d850d09612ab623e8666935f0c644d74aab863604e41bd4aa98a2e) (q (ReplayFast.packedGroup 6 0x324648c860e987b0c0c5cac0db001d09ce0fd82ad089e232446585b50be617bc5ca8272973b2d840f6860f0c2610ac32f4b958a52140461e83610f8a1e8c46b87f884e7113c5ce8b61172a09ca203c127007909ce1b6836104e6101c2a380d309fe10ac01e4b9d86c21ac45f18aef95de20fa203c83f173a07b410b42ad83f632a45b082ad080e3242156c1fb192e14941564cb388e2157a5cac4ed0c1a11c432f42ad855a16d40fd8b9509720d4c6598c4d0be23162659c2a5053d2e562da844f119617cc2f78c4d1896260c3588b950a8d3246005842d192132c6295802c995f214462586b0995b09dc46a4cab91fe1fe24c1c107130530063dd8c010f7d32a61a98c88992f0ab40fd8353119617bc62c4c9582e2003a649c7b313221e824c1c109054125be168829e870311c401e42ad992e07ec15684ed0702101e095898300790ab664b81fb089e293c6498405080e100c64a85250a6212e42978ba507820ab44b78039006e329c32f89f692df1aac4b7824106de00f421585f909fe09941698b67016e05541c98ca1841e184a4bbc977007925be5b08ca0855b2e9429785250bea25bc32c8657055a32661b4803c855b326465381eb055a0634626496f92de27dc6538c9906ce00f2653c1270246329602b800e99470c4c186879c994325bc01e4c9f8f7221fc3e54c9b909a0a7264bcc5f192d32661b786af125309044944c9783f6325c297887d192e326420181fb0a5e14945d284b90bea326c62a844f193b21345804c9b86a61abc1084c9983f6324e22789d719260f524cac995100d084648c867b0422084c13382a118a9325e1a9887703f63256464834b1927002c648c4ff01fa048c06e4b8995f20a820fdcc5f03f62d845c4897992f200f2647cc83191e0f4a622c4f509f2275c6308c44991f00ac5cb4381848218320fdc1fb0702317c5e54c8d801e322e01e84691611321e584800e987b0a9457d4bcb908a31cc27a4381987a2f2c1c0835318c71a745628641101d0e061a98877070128561668a1505350e060fd8c3d06ce07f46318c8707a216d427a8c11124e11ac2318c7301a200b451c82690702085a644cac50fe9321e631835310ee13d464185ef17c5321624c84729907111c1d283d2990319043de4c7f909a0a8261ecc5f187931f63df89910f5931b63da89910f4530f661e8c6d06dd31ee3e68c798c2e1f3a61ec039124e30f263bc27706120bb2601cb831322300a632cac50f9902d605a82e098c731940fd8c1101b631cc6314c758d5e19ec2fb4c73874a003a5b7cb6f0f3531c6166874698cb31941a98877171631bc25f840513ae13d2637cc61182131b601d892709e931ae02a809698d319244084c339866319e201844b0925067e0cf821698cb0d2c631cc5f09e931860298c4e98ab281c62a879a98bf0d4c43b4c578806112c1ed423d805200ac1a641fb847a07ec5c58bc4848b063410b423d83f62e2c01e8239113608f42da8170847b2d8411e803718ae10141224c5d829e00b2122c0090489315e01b800d00120f5401480dd1821091625f8c4f182108f60fd800d048a315c2da823d007a036409584f7124e10940fa83d30c1e17bc32f423d847a316e0f7817098af09140fd834b18ae04ac5e24c5789ee03645e2424583f6315c2da8245124e2d8401e812b16c22e2401e4c59979e1a725b0c24116c109161228c5b0256316262dc4f7019a316601e889b047205c262bc00d07b20d2c014824498871aa433d4245848a30f6095812309ed09160048c3c83f7091462181fb080a00e40048a79189e12fa62ac0490f7e1ee430e87ba98a7312c041818d0059313e07c80dc83f700e4122803b0012313c2da8c5308d211c430681fa98a725e401c803b001207ee53c80dd004e07ec1564bed8bfa2f24169817117da074a628ca070f7d313e01c8245001a00241ea802901ba29e2622c405097d22c613b88b09887091401d8039001a3114621841d08560f4c2f78c4f06dd311e2d087e898870914622803900760dbc2da8c4309ea11c43068c47079a313e15e8be2989b281c3da4c4b909a3126166829a988f00341e98bc902e200ac0fd4c4380720914622800d001217bc62183d2984f309c3f34c45848a00e41a58009001a0f64621c029187b037427e424594f20bec12285b5055930de2d987f297af30a4507c5b30c3a1ea40bf8794848b0d4c43b824493470b6c53b4245934630dc53c82f701a60bec00683530752173c27a841d085611ac23183d5080a17d4122858d0d522f5c0b98c3c848b00b434a8353097e0d84357867b048a08445078c3f931e30fc620cac5102130fe34e8c3b0c3a1f3411087a8941f020457d82b5158a1f344018a0f0ef930f6614869d0b6630ee3248808986f0d4c43b89a3186e00342f783d3088e248c2da85cf09f60bec0b88c39834630ba61bc9a3001a0f641a583d70056112c2fa84fd09ea0bdc2ab847100761a541b08c3584da30ce357867a98630a6c15082d1010d30be47787f4985316642d088089347268c2da8c2f08d230a427e4c2f934616d427c8c2985f60ab61568170934729e417b89a3085630a24d1ca7905ee1a544d14c2d8d2a1a3c19686b0985706bc0b84c298d2a21f2613c5171001309614d82a105ba021a611c59b0b6530863f98a410fed2e0e5c187aa9347248c43ec87d1345) (ReplayFast.packedGroup 6 0x2ac2f78c83191e18343098657018207c212ec42b157d05060f3812584ba085a055c34f042216d40fd88cf0bfa0f3c05582d307a204943558ac70716097c132802d12ce050453c803c824b17f466d8ce117fa003c5e481f102e102ae05588cf069e08442da81fb0bfa0f3c1e8857b096e31c4092855f157b10ac55e4125807200dc08f8129024a197c02b810b18a931c627c84f5085631c426a82d7007a06c41598055001e261c619457b897e333c215857b09f215244b0c69b18b228d41aa8c808af731c463040ab8d5a233c1a782110b6a07ec2fe83cf07a2336c6708495015612dc26489610af600f451684f3021600b40f3825b042d258635684f90b2603dc4b040ab897e165c5c680ab00ea028c1598bc9001d3256167829a919f084466c85f3079a16d46258c6c879f320c1e98c8f0c1a184c51680290012233c01c865e869f336410885b503f633741e785fd05a6337c1a78ce3192a10ac30688a309e9338e01c803718e2197c27c860f0252083c0b782b2879f0c1c1e785f3079a21346498a0718fa2b043db4cdd99b208442da8cdd0bfa337c1a78cdb19c2325664a8bfd85a600f40d88a8704be02445fe4ce199b6156463884f899bf213455c8447199d337666c82110be60f344268c6c99b710ac2ab84f4992b32540f8800e992b183c5ad8c9499b3316466bc7c519a30d543da4cc985d604540634cbd840a199a0f1c2f105da08940f1496781f6259a64bc83910053116068800e95d71fc428b87e0949b0e2c1c782df02a91d965f58182844712cc07984ae84231d9464b8211149a00e40608927084a275c34a8865080a100c34786b10ab2088c27c4a4d8eca325c5758cbd19921a543478c450af215245268ccf020a1094016820f1206183a664caeb0eca325c1ec834b005200ac27e8cc901b932f65758765192e08442fb8cbd0796333634782bd0d613316028800e997b325c6664b6b998a15e43474aeb8eca325c65e854904222a7e156869a919f03740f8847109f51d963b28a9f119e156417d84f9080a100c11148cf84222bac3b288cf0a92155c2fb8405007a2a7c516834b007a12fc4818b59945a1094619860f03ce334a516c60d0476184a467c765153e13d4622834a8ecb2bac10881fb16b21d946688039006e04a408f865f16d628b43fc86ab0a92183c107820b071e233a516c03714592dae2a489f70c1e05bc3fc8ad3119f1a7c46789cd16d533461088aeb0eca228c2af8ccb88561832604c1b104851d961088aeb16b217dc5b183cb080a302428084b9174a332c3b287f89997064c55c4cc7830e05c2570cae1016e0b7c0ab4c71806e197c0664c0989ea10ac25f8c45198e2da601b865e8ecb30243b28b6898131ef448687aa96b308442fc4aeb842221f256cc1930535258635685930236054a467ccbb16b21f42412c29d039e0a82305c825100109162358926842307ec1228c97042224a42fa8029088e0f5c17d84fd199e1a5446988cf00aa24b449a4211842217ec2028245192e1a3c4bf86950cd230241e5896114ea04141a382a7841e183a122c21103f60ea41538245089e232425c8ba5153e24a41348cd9109a182c3348ad88c1733644fb8c70848b0a9c10883a919960304212834b13ae24a42028cd10cda182c5758cd9048a12fa575c14915d50916041807b109a00b4122800e99a3084466580c113ae1014212892906960ea406684f919a212fa665c21119ae24a42fa80290056111c66582fa997f0c4c1784c5d94723172619c1f10c1d30261a5860c854f08441d48c33089e232425c8ba5153e0f54494840319b632fc60484f10c163364153800f012a015a153c18d02e20a9c14f4c099812003c06b84ff0252015a65fc6af197d336e3578bb1197f1d9c33d4c33842232fc49485f5005200ac22383d705f613f466780c1119e00245d8861103ee12fc01d826117de30ca066c0cd01ae315265fc2110bf6101466683cb097e333c66b8cdb0c76182c3348b270796173c27c8cbf0cba014c0078c4d031a05c40d187c512222cb43dc4cdb8752331c668c55919a2336650387b90f0a2dbc50e4cd7842217ec2028ccd097e333c21583cb175e183c0f88cd319ab079c01e4cd3805a01e603c800e99a3020c03d8c5598aa00b2667c4f5198613f2666c3d9069600a401584f5199713f44678cc980122e5a663c4f90cba014c62ac9f7001d08461088c9718aa32f2662cc1112c2330e0928c6098ab152434f869b12fe3152496c5fb059e2ae40e482b2842308442a4892c99831a7c34d8c558c9232d2496c69b18762edc634421184220bec2fa892d0d522a7c65f492d85f62d8c1e58c55109a0b3449684b9053932fe20284030b1908461088a9f197b13d4496834a99771ee41aa87ca84230bec5b184030d5e24b4280821085f7275c1ea844f09e9084625c8ba504220bec65cc7bf06aa1f4265bc649122132d63dd83550f9932a60bf87ac992f14bc4644a9f8a4a2322496c4f5188a00e449342fb993e1a2c30e892c855b1904324880e83f707ec15682fb19510e061b58a9e85f70e943098b6110460bec27f812b070125de0f6861284e711cc01e41fb83f6113c1a9827318b224a62f885f507a909ce49482730bf20f3c2fe4929855a0d840fd82730a5e0ab42928ba50d5e24a41a9836d12ee3222494c03b18ce24a24bbc1ed12ed)))) (q (q (ReplayFast.packedGroup 6 0xf227dc90318390bee37184fa835b0bec0d680a703f6261c2a48b53187f240c3064bcb99462d4e27982fe930f0bec0d680a703f613ec22386e389e607bc27d84f3060a1b8c0f68129001e00b408280568dc713ec279830503e6323227dc4fd07af0be430942fb835a029c55081ed09f2036427a842b03f60bf44228215001e26144c3803c835b1b8c3318bcb190e029c0fd83a90b9e0bec2a489e309fa030461f868709f617d449483d708661a5446989a705f219a433981ad007a114c614869f0fe616cc103869b045a19243e6863706b22d4a0d6c1ad048513ee17d8c870396173c2a483a918521a6c27d8b850b6605fc3248794987f321c507cc050ff10bee37180a71796321c0e581fb0752173c17d8c790bea07a417e8335042a0ca45078c3f0346316a507cc2909f6283c638c9470b6530fe6148c3f0d32171a371cc8710fa1a540fd80a7190e2f2c63889e3018213f443e865b0bf20be46168557007a06b43718ce098e331c463c4c878b6a2f2c05385cf17da31e461ccc3918b531e627a84f9088e31ce069802c9797029c5e589e3190d31c60f482fd066a21f2637c6150f95316e0f4817097fb0c7463c4b098392090a4a3cca90f311b8e0e6824284631aa44ba421184221faa0fbc1e9005907be0fa83048397029c0fd82310396113c25c8ba515f2251c5c441cb814e08c40e58405096e07bc4eb8b0903ee1b8a496c32713451b8e2fd86e30312003a371c5fb168213520fbc2310396101405384b703de275c58481fb18de07dc49641ef8b6a0f445c441cb846212fc03d800f014e08c40fd88a9160e12fc041807b18e62ff462d844709ea2e640aa83cb003617ec060844b18e206240f7847103ee072c371829b03a231d20e5c5fb064e0a5c63a81cb05652ff62da83d1114e2be45fe4c7198e23392639c231014e07ec25f8c7300f62c1c6758cdf13ae17ec00d82fb0182155c00781ef831200f40f781ad04c20bf414b81d299bf12fc03d808319bd33ae639807b010633962fb8cdf8796316a639c07b010631c61e88c5b95f200b45fec2fd119307a40074231814e07ec118844f1192232c57c82ff01b631ca5d6c2a101620a6a58bcb09195d23ae28b87e8846323ac0538c5707ae07ec63885cf175a337c2fa823089f730ec34d423187522c241ec800f124600ac0148ceb162e22a44918c5b0d5e1fcc584823109f630c2118c03d17fa261c118867a89f700ec61a863b08e213ec17c81710346306262dc039006e198461a4bad91d6029c0fd8c710752173c62d8cdf175a3394675cc2919d305cc61b4ce5814e07ec6388c5b161213d42ab8ce499cf2cd43834c5b81b2156427b4bfd98b600f2475c0a703f631c466f85ef07a600a401588eb183a18ec5fe4ce5801e338601e81ef036605c258bc32714ce2c5a66fc0a7115207ec6388b0917c632be491800e99471834516865e98e716d41e68af905fe034c6184c71888e0d2c57c85b505fa0bfc5c480db0cba07a463941f783ee025a2aec03b0ab9315601c8c60921728b412e890a932b26544024b6b95d61fe2108c8130a2e2012053c2110b6a029c5b5852f119617cc2f78529189a14a42278cae96d7029c22782110b6a2dac2f785f1119612e4280852518e21fe41e788ff05412dae0538501042216d40fd8b6b119617f45d285250d56315413287f911fe0b4c1c54c558ff223fc64a83ce96d7113c28085b50be61fe463687b510fe312c3e243cf8d16328c3cd88d70f5d029e1e78211014e1a3c34a8b6b18aa0f4453a88650d62333e2f88c4c98ab337c6418c55196f25fc6714c81996e1ed25b5c3cf0422029c347869519be173c26b85630d461a9c2fe8ccf16d613d449382ad0d3a1a6c6408cb4999f16d464183d3126a333c55c43cf8422029c34a8cdf19ca17c41e783d10f6a1a3c34a88650d6233846734c9183ba3242673c86504ba28f42a484f901f600f401681e70c1e18ec48887c499cb1a3c34a8cdf0bfa1a8c490844714ea313266fc5f3079a17bc53a8865175e1904608c7b513232644055c9110f39029e10880a70be202ac2da8c1107a2337c6388ce38fea19244b34cdf8b9e135c2b187f51912337632488f111de1a6c114845d0232091a66ac7b106aa1f02640c45311de2b1408c8c7d8452091a637c4c9160d31ae077837e9823084405385ef0156320c475c8eb119d300e2a48cc097db1524467c69b0aff19243fa41f1980631f2054cb8d0b21029e0f880ab042216d4467857f1902323c1698cd518de12fc60886ab09aa029c04880a9182a2fb40074c11899231ac6084cd583f602ac2bf8c8f0b9e30e45694c8f855a259a640cc8318ab0ab45fecb2709e92ebe3de89910f552d663dd89910f5115fe46785fc8aef1efc3db85170f6507c605581f083ef04a409084f683e300e449380c0815708440f8825d07a202ac2da81fb18aa07dc5d7860f186632042af84f883ef09742bb86a9175e183c6198c8109f207dc51c820f04d215fc1c741f783ee334c1318bef097d15de12e8baf0c1e30cc64084f90aee12fc5ac803c8aef15e42bb8bfc9903311466a88a698cf034427c4c55842207c412e83d1015617c42da834f18ce3154638cc4b189931561a786af17922ff6606860e979318ec4b34abf964e13e24b3c7c50af724443da434f8ab213e4066811b0cd219ac2c941f18422) (q (ReplayFast.packedGroup 6 0x12641fe803c8a87041c02b4297816a12641fe85f100160a5c2df43d98c7627da14bc72b0c1e184c31d869d06a61094395803d01b20f6427c829715c6151a24cc6591505100e2938cb087fb10ac32b860c87b303640928b9086031d4418241118a022e94345856d03fe044205acbed016906b629284ba816b06b405a85ef00160c041c08bdd17490e0625d84c301021352180c5cf0ff21fd4312864911e223bc56286230fe21a6c11487a312b229a214bc4f9060208545d241ad816a002c292886b108a13d425d84c301b2105426480970ea2173c3fa85a10c9223bc562860903460d4c0ee82b3052e0bf205ac5ef0be2173c0d680b507020c9c1b082cd160620b417e88b3053a2b1c06d81990322021c05181f9046f08dc15943818fea192447888ef0fe21a6c22e8b6b0f1a1f843ea87a30a9e21041ef89b883fb00ac5b640b58be2002c0fe85f1035a002c3fc85010d160c1c1ec86af016a16fc0c8838101fa151c22683fd05fa0d4c1b5869d0c7630d21fec54318190f663fc8b6b19dd0e0627f844915f207ee1c082fe835b06b42f785f100160f64118848f178607ec63984f887b728e401643d9835a17c400581fd908a16fc27a84f901a607f40cc8191005a108400741fd8e5607f417e835304b7263c632869d170a2b14110881083fb08541a841ad8a4e14ac01685f1001606b45e181fb8b7e0d840cc8b48835b002c2f885270a5602d40164125842a0c0205ac5010b7e0664395821505fa0d4c6208353158a33d2053c84d042d022601e80d909fd002e4648089069606b422783d919be029c27f8535001602d406e8039024a328c6104125919202241a581ad089e0f6466f80a709fe002c29a80b501ba00dc294883f024a20dc1078ce4824b0f6c2fa83d9001a0ea42e78c2903fa31344288a7519d22f5205ac8c901120d2c0d6844f19be029c27f883f18ae293c0fd833512ee036405a85f90cb611cc01e825b130d02d64648089069606b42278cdf014e13fc06c883f066a315c52781fb0d2219a449482fc814f06b422788c901120f6466f8b630a560d2c27f800b07b6101462b8501014e037401c811b0b2a02d44908ca2816b21f435483fc814f06b422788c90112337c5b1852b005a0d2c4bb887d035a113c46480890696337c5b1852b005a25dc1ed81fb0752173c2fa80a7178609a4354838b059a31c2053c8c9035a113c04483db0bea0d2c1ec8cdf16c614ac0168977001614040fd83a90b9e029c57c82fd041a30c2053c7f90f8a2f5c46b87a681130494053800b035a100c29a83a519be13fc06e8037007220fc1e1800d0b6a113c24c80891946338a044c8c9035a100c2948125014e0f0c267844f0b6a00341d2883f001614d466f84ff01ba00e401b849902362d9c0fd85f1003a06d4159866d011202d2336ca75186112664bf88650bfa328c1328adc8807049405383a519be13fc00581ad01fa037401b8039089e00b41e1800d0b6a140420185fd194607f43fc87b510fe1f141328cea8807049405383a519be13fc00581ad01fa037408d88c9089e00b400685b50a0207ec20189bb104620dc336820f071e0ff2201c4ff01fa037401b844f005a14040fe83fd04d232ac10b43fd8ff21ed443f87c483971f9423e87d2824b33742da88c919be06b422781fb039620fc29a8529066a1a44358812509320ff42018cf30cb62e0c1e188f30dc5126664183d3093225dc1d1865b09fe11cc2c1c0d90079072e0d6844f03f6072c01680d315e9072e66e8cdf035a07ec2c183fd080633cc32d81cb170733b423941cb83f606b466e8583078633cc0e580270b6a337c227850111e61fe45c181250dc700f406c8ca9001d160e46481ad089e009c2a38cdd19be14040fd8c8307a617f44bb800b0cb629cc67b80d90b062e0c3fc45838746009c2278bc30dc6099401e84730b0616141c74b838d162e0c5fe8cf499bb16d44648cdf035a113c2f78c8307a6002c1d184ff01fa03640168cf719ba0cd434886710cd224a45ea4cf78b6a2be46184cf58f52235c3e64cdd919217bc64181ad089e337c27f80fd005a25dc06c850103f6135c3fc8cdd19df1e8c46b87c499d723fc10b4cdd889e151c2b1802d0bde0f4c1d18c830b9e1aa41348bc30dc60e3c01e858508e618ec3fa8cdd0d3923260d6852f03f6232467585f70782029c677887c99e733b44bb492983ca09ca464c1ad0a5e33ac5d288c91252283c1d2882312ee2f22494c1ad0a5e33ac22781fb0752173c05381cb125233bc638cc290fe62f5c6384cef974a07b467748c9835a14bc6758525174a337c0fd88c9074a0f0427f85fb141e09a441b8921041e2932464c1ad174a113c0fd80a717860bfc17e80db119133ae0d6852f0a0207ec1e480a719d61fe4678c8ff05f933be5d2861319db13c45394ceb87922e9422781e9172a2bd25ddcbc3060111d65dd87f68223044423a4cdf99be2fb2672c9210d21337e66f882319c318ec5934cdf835a13bc22781fb15ea029a654c1e9060923ae47588028dc716d41e381259786049401641ad835a0e9437184f4991b1e4c3ec89ed0ef52f1e5e3858e990f23bc65a4c0984c2302263cc2630079316e13582d307112ef63d0817f0f152d4e34a83c517792c26194812583ca04924c3c1e51612085a481c61d184d1b8e0d683a517da0976060825d145a) (ReplayFast.packedGroup 6 0x110450488770ca6265c1ac8990932f0afc36c87570c6e007c5d3827b0379264658786370eae1d7436c86d502260c6c1bd487782fe0afc2d983b1141227e42e285c70d361a7422e811914ca26e45008aba8c4314bc261869500b22c2a1fac25b12fe0fd220bc8f108ba23bc310861f158a04641148a69006a27d4394835e87eb192412d80550bf6173c34d854907ea14bc27c800b0976130c265875087eb23bc56282290c921a6c478845d131e30a426b87f307ea1e0c3ce87a114ca27e41aa861f0dce1c2c500868505030a0400184170c121cbe31081e087eb08a408c845d0c420fd43c586d9006a187c366870900d22b540d543f58c4208a422e874b02fe21da12dc0550b9e096c1b883f5101a20443cc8c690f5a1a6c60c81a7132223c21dcc69b0b8a1a7453283950e5e0ee24c8cac508ba04643a587269193194c4e5425b80aa30a42e784d704b60fd4406881119721f444a18c6911de23c44a382e306ae188422e887794ca16cc30f86e70e160e540f08417108d0fd63fa80551649072616282c70ed102d603d84c280ab002c02a81c90b7e05cc1fa80b510ee065c0c58195172e20fc2128695057a00b407d8abf13ce28d446e87b490ef002c02a81c90b7e0fd405a88770e3a313419e899090ef21dc464872b0c1e18ec60848c9842a064453a8425172d072602a800b0392265c48e88c8932f0b3419e829b1323066441f8694919302d41fa8c63196a33042fe81c9055a0154005887714ea14cc34786b10ac6122c2288415119126063d9892992221f0a464c5cf0b42046426b860911e20894463c45d048d072646383f500aa232405a8c63153e0d4c2a4800b12521a541a08981039216fa4c0cad316ce13e2494c82b107d02ae055879a919302d467148c787ea02d402a85cf0bfa0fb446488c70d4e3132464c2ad131e21dc5ac8baf0d360c1c63189910232321c11487850f5e16842e2825314e211741bf843d0db215a452248778d2a206e34885290d610fd602a800b016a0fd440d85bf104306640c8883f172e1a542128a749037015405a8cb687eb015450980b5199d0aa63488215107d07c6290851f0d99015e265881a80ab07c402a80b50552015a172c091001d015e5f1800b00ae18ec49485bf0c1a06640c88425005a0b940078a3d00ee3272172c69918b1015e005869b0a9224a42df819903222e5c2128057005907c605a87b480ab02d415480550be631b202ac0b5055201543da81f105ca1fe20f8c69d03e209dc4f342e5801602d415480550bfa1ed41a982e50d3628f44f382d310420b0449485bf0316072400782b301221dd2172c54912521e8c48685010b7e13d427c818b032a109400780d1005907c634e89e713d20486189876280ab02d4154865b03e23004156869d06a60d543d187f9153e1f1413b8313121a1524280800b09ea13e405e82f103ba16fc0c581c9039a2b4c121812100aa00f4213800e8553002c1fa82e50b7e02d43da819903222e5c212802d085a21dc34f854900af311400784f900ee042402b82a9053921de1aa8b97084a00b4216800f01a201dc02b82a9053a0cec3e2485381062322173c6c50e8a0b9a410c82110a51d8e64882ea87eb02d417285f100161ed43c683f50ec51dae189827705d51d8e34e874b0f451d5615f82c90ed50fde0d3899687eb18ec3b142e787ea0fdc21c848285cb1fe405a85f10f1a173c3da87f509ae19242d088f1158a305c34d845d05ca1a2c221862506ba1b144d087550a3a1552172c45d0b42192417282e710ae182421b839f082e1c2c518467397862fc22becba509f1150e3ef87d30a2e1f5a092cc8b108902d600580b5024a16fc47985430afa24a4339883f0d2a0cdc0168425162d19ce10a8b9d19e61a522bec5f10cd227ba2a1caef0d1d0bee1b68bc4824b02d400585bf024a0ab417d818b032a20fc3478c2d0d2a0cdc0168543001e2c9c422454390ee10842be89ea85f702d400585bf11e60494156865b0bfa1cac2a1818f02d620fc3478c2d0d2a1a9c19b8275005a122c228841d16420bea2a1c5bf11e6066c10a86950d2214a4358872b03360854586854309f6160e1b28363007904962f8800b016a16fc479872b15e204940c7816b107e1a3c34a86710cd219cc19b802d08a2107417d82f709f204ac2af42fb860a090c2c141258be202d400585bf11e61cac0cd82150d2a2c3417d800f150213bc4c0803d06d60492479c8a9033220fa17dc00b016a16fc2f885cf0336085434a86910ce219a4007819b042a1cac17d84fb11e6261e278830291e70dac04444fb833608545a442fb884e13ec239412795f20bfa05ac8f3016a049c62f8abd194610b4276842505f62f2a093c00b016a23cc2df8929024e32bc4c38425085607d40c7860f154200b432f8b6115c5049e06d8761108a13fc5ce8b61084a10ac01681270079261e005800f125310b41d3860d08de328a479c0b517c523265d284c290ef13e427a80d3084200b2415c1950b7d1d8606d884514e60bfc27f8ba50806042422485468dc7100c14b45439056003a27dc3dd11e21fd214bc59308121642092c72b024a066a05ac297016a17c400585430b7e06642a4887706a613ec069833105fd19b616d8bda8a871d84670860e824f049c2a14297816a002c14b85bf033219b406c8aa109fe10941b68af48cdb))) (q (q (ReplayFast.packedGroup 6 0x12a05ac4f9162202d426180cd189d012e51c84ad100e1e0404e804a895b18c443f8abb0f6d0ee61a98ae282a7173c51c859900aa17ec12d80230a9201d425383ed02a60d4c34c8ae315f21fe4319863107722aec50e817f0f49054e12d80230a921a7431d8153170e2e920bec54915f203dc0a9c84515062a8207bc17d174901d6263852510d626745e38cdb162219a435480f70236002c0a98c33097a017e03a800e8047008c02a825b0bf6187c00584ad00be1a7c4bf8353162e32ea02fc00b095a0fb43318a1300be1e2c3c8869b1156195424085010a2a14640bb8571140e07fc3c288670059017e509800b0b9e017a1cfc2c5051a26bc50e831b138905f60f689870c21017e256805f073e27343d9869f06a62c5a02fc4ad07da017c34d865502f9017e34d865500bd12b6212848d0a6611420bec8ab0cc62afc24085010a2a14640bb857102fa082450e84ad10ee1a5e352869690ef263c14a879c890315b42b581130db21d0c21e848080bf1a7c1a988ab0b321a1c2ff83ed0cc627341ac88771186017c5908425091a1142590c1770f362c5e571895f183d05de53a869480bf1b6436382c50a0220fc2b688fd03fe0dd400a805f02ee070a30fc0550c3e1fca58ac29500ce04fa30fc61f0f191b8e31985708c3f1b8c01180550bf60fb433185cf0c3e1fb43f28b0b8c62247c3198a39115615c2581c8ab13421a7a56eca19134127ae3db894b862e2682416cbc31295187e011869b0c76096c60d85cf00aa17ec1f680230dc6187c416869b0ca6096c3fc869f06a618c431989eb0d6a1e9436b8a8d8f6e28464d085218a422842416c69b0ca61f443e4863113d61ad230fc6e30046015412d85fb07da198c2e78a390c3e1fb43f286330c6222ac34f8359104e1b643a1856e8c3f0dc435786630d36187c31d802b084a123461a867b045e1842371c02300aa096c2fd84910ae620b415a82c50dc615642ab87c50d52124434d869f0c760d4c1ed814f18f20e42416c25b00aa17ec248857300460fb42e78add0ab2155c546869b11561a7c581863b0fda1f0c31886330d520f6c07089a10f66034c33946d7909a1b5c4164b038d3622ac34f863b06a61f1401e86a904c62dcc1c787f913d621343d14a8d8cc61f8430fc3710b3217fc34f8a8d0c66187a56ec05504b617ec0118add0dc712442b9869b0c761b8c3e24ae385fe1b5e17e80d30dad2b762e789cd147212442b98add0fda1ecc31886330d3622ac34f863b06a60d6441386b901c200b44fb8a7303da036c5404add86e2173c2cc84910ae617fc3318add0c66187c5874add8b9e12442b98663151b0dc451c85990bfe22ac34f827f0c3f250443b87ac84ff18c4349402380aa096c2fd862104fe008c3c645678d3a195441386d90d721c5412b8a8c8047008c162897f0f89008e01187e0873f25fc3e1420583fe18da0dec35306aa1ecc4af89b8813b04ec597404b8a9e28e42a688270e1a18da011c5cf1472166450983ed0cc60e7c00f802302fa081450e81c30762187c55f854d0a9e06f436c849f0d8e005402e84b10ace1a14025809c8c3f166434385ff10ee2c3c30f88c391861e921cfca13073d2afe4bf87c891870d4c1aa87b71152257c41f45738016293a13fc78d04fe188402a88c30bf503b63a180ed090215ca461c6630ff218cc31885cf14720fb446187e5157b15342a788270db21ae43a1851d09021a2c0768572918718cc1cfc5cf07da1fc451c85990a9a153c1cf88c30db92aee2a6854f104e1ae44e5c51d06421a2a13fc0550bf6188412d800b13960a0c13f87f89473069c32a8b2c92830d4c65c8af905fa250417f81ed033a1974150427f8922293c3f086310b9e2cd42b1854909ae276434e88930c76091c08986e317661524371827f0f891b8e24886a9147200b40a786e28daf07b4016427f8c66173c2cc83ed163e0dec35c86cd061a1cdc13f89d30d0a1b5c022868909612a0e0f689f7150320dc0074a4f884a149c22849ef86422ca434549cb8ff2173c4e584d70ac6276444983ed0f4627ae2cc86310c6605fc12885b30d721b3436883b10e6e09fc4e98abb0d7527662cc8b350d320464463c8c70b89272e2e78b35092216642a483ed0f422ef415f87590c6216cc3d983b90c761a6411087c30d5228e44ddc403154126e641f8aa0932f10942284991849a2c52128c32304a1230e39c827e8ae3009435c8745104e12040898570835b131c0d6456f8d72120428e81390add1c261068b3c8d6b145c48f8a2517521a2a349cb1f1585096e12d87f48c3f0b142a7854d0d320d5c4fc839f0dba05f410282090d96070c39f8014873f153c02f427f800a06941f185c884b7096c02a85fb0b9e188413f878c8503192460c88f1158a11741ab8119006a1b74384873903560ba40b3868484ff250c1418c2907da135c47788f1158a046422e81a5034e192453286dd04fe1ce448882e905021a1213fc11908ba069c01a86dd0e521ce41af82e904fe1a12140c61f05010ba622e839f07c509fe13f82e913720e7442342818e161b9c140462180aa1fca1fac6a902a2230a12dc0551852198c2e7825b0d0e0fd440487a90f2a05fc15f800b0b66188422087e9076221dc3e686a50d6a07fc4ec883f0d261eea35ac2bf0c6e1d5c3ae86d500d228ec35a829090ef05fc15f85b30762) (ReplayFast.packedGroup 6 0x140434585cf004617d414180a7024601d418b8631041205042a6854f19cd05063eb87e5001e0ed4366815b13a612ba03ac6310f621ecc3db83b500ea12d40788ba88247002c2a48205080600b4633854908062c440058205005a17d400781230cd219ac2c68593029a134a091c3fd031217d46198143178e134c03e8b4081af196461940a78016012c2ff854900aa008c33181ff01ae20343dc81231002153450c80a702821e9c486851b15d105063dc802b03fe0504280851b016a2b7448c41418326079a053c0550f72203461380a7121a1e9a091c7b903fe17fc33181d10fce048c3d3890d04a2147c57441238f72099c0918b110282096c3e541238a0223fc64f86a90b0a21b206bc0d70ff1037621688fb074d035e02a85490096035c0e8800b004617d40fe84f90702037402984c281bb13e45888267004e00ac00580dd001e0334091811b030e19a41a4839105be2b9426141fd80aa152402580d703a207fc01185cf0a0207f4170c68b0c620d3c2a6854f05c20c5c673434f8f6e24343d242e187721e6a0fec1930a02079e47f8c9483a300ac292886b16220d3c6308b9a81af012c2a481d100aa008c2fa81fd1622099c013802b05c2003c27c84f516ce035c2158bb112f2124c5438c74814f07f4588802304ce00ac02a85f503260f3c27c84f501ae10ac5d889790926079c0538c74879f003c170c1eb0c3d096e1e7891107b2003a0e8c1d10096008c12d854905c213e466d80d7007a2ec40f3860e85c31524588826705c21aa400789f707fa19ac32c8b750b250b861a4800f030f061c0f582168283064c015884d05c205044bc425b8a922c442e783cf001e07ac12d43cf832613e40298ab883a307fc02585ff004617d40db86630b9e14040e883cf073f1f7c3f687ad0b320ed447b84af02f2127c24e86bb13a61d6c36384b50c6e019c1cf43cf8a020f3c133858504ce14041e786a90d160c1c16983928b0b05242c28bb11885074626b85cf004606dc2fa804b03fe158c14187290326099c47f821703ce0ff40e847298fbe1fb43df8599076a23dc257868314fe05740af8b2d0d32118432a82f3022e091a0e8c03d021a0742170c6a9029221b20e8cb35048e2764449404b80aa1fcc01185f503a20b842a4804b03da187c2a4804b04ce07b40158089001e036c3b08b0d09fe0ca421586af092619ec349c36d17610ee64ac8ce685c31524292886b19b603641dc41d18b9e008c2a481d105c21a4c55046d786a60c12349c54901121a4c0fa81f30e521b5c2a34729820e034c27f842b001e1d845bc803c8d271ca434985468e53034c0848302811310b41fe849901111b8e0148c1c8daf1094457800e8d27109430942e183fa2c4442281ed001e096e4fb8cc70c762dea0e8c00b0a92008c2fa85cf03a226ec2cc82050a9207b4133883704b60b84422800f0c3f061c61543b9893200f2170c1ed106e1404170425b9786096a170c2e103fe06dc3ef87ed0fa21eb447b83b504b60aec0bc84af060e1a0c4e989f311aa1b1c366839f802610f41fc42e191fe096e10b8b0d030e003a0e8c00b03a208162478a4e83a308140e681d115f505f6197826702f9081657c89bb02fb07b40c9821681ef0884076c3570d25012e5d28aa08047188402a85fb04b6008c076804b0a5e234c347800b0d2a05dc25d84c30d46132c3a882e115ca13e453c800900a2157c2ae8b8b00af06d4159404b8b9e015433185fb04b6008c076804b001603dc02b817d0f321e441028a070f0a2f0c1b08ae2840b0fb448f8631166a22ac2b881ff10a600b20bec5cf00aa198c2fd825b004603b4025800b01ee05f4503866301da015c1f6869f06a608141cf8b0b18a10e7e076819e840b1edc0cfcbc315c505f6005805707da21342ff85cf147222ac34f83530dae05f440387bf14620b343868ac7131204bc016843b040905f634f88ab0c6218cc0be86330c6222ac48f857082fb0d4c36b87b7134203841668a15005a1d4c106818d1501015e1f6819f0f321e443c3817d0ed2015c4c7869b0f06194c32a82210c620d6431989590e0d067e25383ed033e281c4c7869b0ca619541cf87c90f3a1f444ac86310dc50e7e34f83530bfe0d6441386d90dc21c343a183b9100e1efc3d68947143a0e7c220827b15c618dc183801f049a2b3c2b7c73f00d90ee631886330d7215bc19087a50d1605fc0798294833f0fb402b88ab0d3e0d4c4a081530c6218cc0cf87c915ba1eba0cfc9cd0f6e1db40bec8fd0d36147428d86530caa1b8a0a9caf915c503de0058055035a17ea025c0550bf6096c011804b01db109424683cb0a5a1142025c04b0f1901d63188633166a2aea025c00b0b3201542fd825b0046152403a86630b9e135c51c804b06e203dc07686990b8a1fe4319863108ba046401a872906be2b7412340ed8d3a03b45038c510f361edc31989590a9e2322076c69d0c7628e42a480b50a022e940ff87f911260fb4318868b0fe2153c41386d901da1ae207bcbc301ee18ec1dc869c81ef2f0c2a4817d01ee2a8413481ed13ee067a07bcbc301ed012e2e78a3900aa17ec12d80230a9201d41f6866300961f443e486330c622af2025c00b00aa17ec12d80230a9201d433185cf02a6012c256c69912cd012e162869d161e18ec0258a0718a208843cd404b8a9217fc02b80b50a02)) (q (ReplayFast.packedGroup 6 0x14042cc85ff09ae18ec34c84610caa27dc091854f107e07fc28085990d0e198c26b86d30d8a209c375875f00421ecc007803f02821e8413b8685094a0eb41ef83f308f218da0a0c83f03fe14cc0db866314ea064c4bf829b0f860ad416e8567013a1dca010c599076a23dc25784b50c6e127c500802108f22cbc0bc83f9013601aa091c7b70fca091c1da88f7022e12bc0b9868305da0bcc1838b7c81cf15242cc80890bfe198c3eb87d30f6215342a780e709ea10940bb879f04ee1a14091869906b61714092c6c50e760ba2091c27709f202f45028c770ff9039e3d88533107e039c34e835319aa044643282d30e45039e0ff854f0a9a166434386630caa1b14413873b0ebe036c3cf82770d0a0ba4500889f02ba16cc220863681b729d403a4089811226e419a826701af07b40c38c3c809701540258a0e816b03bc10f404b80aa1fcc06d812301ae17fc02580230bea02d4073800b07021fe4455869f0c6204440c187b481cf1a6c34f822d1156039c3fc41118f6e073c3d240e7974a07fc2808631022227ac34540b581b6012c34f83530d3618ec06b8023016a039c65c40b58286158c34f83530d3618ec25385ff036e198c26b800b016a039c31888ab0d361a7c11680e1039e18cc0fe87ae81c31e6c4e6879c816b149425d84c3010600b405a826717dd036e070814101ae012c01185cf0b32002c06e869b0d3e18ec1a98985001e036c3b08a7305fe15745d2812502a604a45c0835082a717d413581530976135416f8bc3071202b42614153884a2e64228861105f219c4526414181ae008c2fa817d174a0502070c0d700961fe434d869f0c7618c431983530286158c25384d715c60c1c345852301c22e1c01641238096008c2fa87df0246054c3cf87b10bfe22ac0e741538bea1ec431988ab0d3e0d4c66a81530fae286456e851b1449048e01185f50fbe035c025866302461e7c0cf87d70c6218cc4ac87d711561a6c32a8570833f17d43ef81430c62002c31985250ac61e7c3ef84a7036e198c26b88ab0d361a7c31d865506a612ec26487710582067c3e0826b0d522f0c1c7858918b9067e18e81e6824717d40be8ba50246050c0a0c00b0701048e016800b10a5039e169826b0bea050c35483910716053c0a48151005a0f6c00d82150912074c0d8803c81af012c02a80230bea06dc33185cf0246035c3f985ff0b3205043ef87ed0f7e1eb447b820701cd05062ff81411156067c3d987a1039f09dc1898631121a18cc34f8a3113421b9c07980e9052605e40f1419f8b3222ac1da88f70c621a7c319819f14221e6a0a0c7b10fa61e7c318863304a22c0a06bc7f30bfe17d40db86630b9e166406b87df0fda1eb41da88f7030205e41cf84430c6e1d5c3ae89d3039d035e2fa86630b9e050459a88ab01ae1f8434f88ab0c6216641da88f7040e09fc0cf86b50f4905062fa85cf02862cd4455869b0d3e050431d81d10fc107f618e82bb03cf235c1ac8523006a03bc5fd41d186a618c42cc83b511ee081c13f819f0f3a09ac5e186a918860bf41c7848903e62dd20cfc25102f21b344e9868502b70a1c25941418fa60d4c319827f033e1f02091c5ff0096015401185f50cc6048c0a0880d0fbe1fb43df8599115623dc103869f06a632e451881530e1a201c4e886368283048c02580550046050414185f50fb21f9c3dc869f139a0d4c65d81531002274435a41538286054a0a0c1230506012c2e788ab028218c459a869f02b61f943d981838c662b720adc69f0c6218cc13f86b515190506091804b0046050c0a0802d01c222ac34d869f0caa0d4c0a986310c6626840ad414183fe22ac34d869f0caa0d4c0a0815b139a1f0c3188a1082b71ecc13f87ae8283099c0a0415384d60b64354884d0715050e247857282830b6419c86a90715048e011817d00961a6c34f863b06a61b8c0a94121864e2cfa06bc54309021f5a053c4b5095e01a4474404b80aa008c2fa81b70b9e135c0258c29014e30ec3ec80d11011029e02580551852008c2fa81b70b9e135c05388110fbe31a4068c8ef11e22b14114845d14ca0f7c08c86dd0e16216447081650355029e0258bb680eb064c64a404b8c42029c005804b0bfe152401185f5036e198c2e780d100ea1f7c3f687bf0b3223dc10380d70506039e13b8179073e1a144e984430eae18da06bc7ed0fbe166447b8207076a1efc2ff866309ae035c403854d0a9e039c4cd82231385039e341849f14fe05740af8b2d0d32195417982eb0da6039c50d40d78fda1f7c2cc88f7040e17fc33184d70ac60814394802d088603844e140d1974a15f427a84250cba130a03ac04b014e050c2a480230bea06dc2e7807502460504280857701a2003c06b810d0242153450c851b166a1b643e3412189ae056c13b89d902410506345820905c1048e0a1800b0a920814201802d18ce15240c1800e80eb029c02585490046048c0a0807501a313e427a80d113f901d62e785f5050601d40a181b702b615342a78b6b0b9e06dc2fa81430506056c50c868b041218c46734183971e035e1fe80d70079056e3eb87e5001e166431883b502b6213c319818314fe1c0c0e7c2230da901d62bb80750d150506011804b014e050c2a4850102821a2c18381d1084a00b408381cf1305074627f80531049073e0e7829c828700345f341418096) (ReplayFast.packedGroup 6 0x842fc81b70bee173c00580ab185204941f680d716fe1fdc07084c30ea213e4071c5491209038630a889d0efa200c3f482c101c2019c56a82ad120a318c44685650a9e08a465e83ae81af0fb40d68b7f02a61a5418380d7065a18543be87e9195a1eea06bc1530ba2227406b82c1156e295c07188ad0762241454d8c6282a70ab411187eb06e2054a092c02101560154614814d01b607442fb83ed0bf2173c280852f055a06dc5bf812506e21f840a980e18ba2038430a877c82a71dfc40782c1082e1a6a092c2230ba2035c07080e38f8608143f440e18582019c46c8ad51402241439b82e881af1dbc102877c8157002c02a80210bee035c0558425052e265a055c055004217dc0e880db029a002c06b82bd015608e45a840ab96a206b434a8307177e06f4070864101561ed413b81fc81c30a043d540d78b32053406d81d100aa00842fb83ed0bf206dc2e785010a5e14cc41f852903fe03844328265030e190444e85d10fc2035c34d845d024a1fc43ba87b50a9e019c1608a4913ea280a06bc1ed106e035a070c5990a5214bc3588aef02a606f4320889d0ba2038c07041fd91aa24a2070c12501c1038e3f887c501c61ed2092c45d0f4a1e6c2a78a49024a07f206bc26501ad061e3d587eb1082061a0d0c79b05821db20c3c7ab0efe1fac160806711b21a0c02584b502e620c410b88df03da1ef20a6c34914820d2402a80210bf217dc0e8814d002e036c13f8409080a061c4328533132d061e44e81a30d2a0b7c41f8265030e074c0d08837001e31641a98091056509fe02a80210bee07440a682f305520d2402a80210bf217dc0e8814d04fe0b7c00b80db0a6620fc132889d054e068c5b2849703a6119c0d08610869300843fb42f390ca14cc212800b08a20a5e2428ca284ff0b7c29486a702a20a5c2ab8559182a00f20a6c021029a09fa170c4cb0975053602a80210bee133417085cf0bf206dc1f6814d1852088c156801703a218543e682a71222122c5df87ba85c3008417086b10d220742170ca3703a10536010814d04ff1ac413f868f03a10a1e10a821303a5053602a80210bee1334170828704fe17e400b80db03a2002c11c8bbf05e60d1c0a6810505ae02ea179c213042a22740d182d703a50b86143827f01b6074402a80210bee1eac0058b5105031f3c11c8bbf05021ef20a9c7cf0f56054c18487bc85531a540e842a78b9e1664320800b10a90a1e0e8869504ff036c0e88055004217dc2fc85cf0a5e20fc13f8287060e0cd410982d7002e074c0a981a31139054e3e787ab0fd61ef42cc82bb06aa09dc025868502f2280458e8152850f008440d81d085030d5418482770ec509fe01081d10a521ac415440db83a2015401085f901b60cf434a8533107e096e0c98c4a81b7074402a80210bf2096c35880db0d1d096e0e8852900aa00842fb83ed0bf206dc2e7825b18520ab4111869506661a7430a8cb484b7015401085f703a214a400586950a5229d411cc48b132d088e15687cf101e0a0434d42058502250a0fec69d0d0a08a40b386bc83cf07d40b841d180aa1fcc0108474839f03fc080829c837b1db43b78a4b0efd060e147804700d9057624f806a8283235c28084bc8223132c58340e793a6301c35940dd83da0c0a068c23905fd02265e18363071d012e25586848047002404340218042173c02a8023185206dc025808909ae19240688942811300843fa404b804617d43ea402181ba012c01180550042039c08880890f7104460058111178200a401589970cd63072088c83f09da25da073c0e70016044434a868f098619c43348105132e0a9c01641118bea060c2e780e70016073c0a081110f66273434b87c2822305dc34d863b0bfe332c34d86550c7622ac34f85990d0e198c0888493021a209c370870d037a057466a826b121d073e07388828307039c005869f06a62c5c0a0c42508a219c434740e789da30fa066c63b0c19008606e804b0046015401087f2811327340c140218b9e17d40738a1300421a6c31d869f06a6022458885ff09f213d4212842b02ee03340a0811189261a7c1a9869b0caa18ec45585990d0e198c0e789cd14621b8438681bd02ba04443e041bd8fae1e9409183b50379073e3d8803d11ee0984103890f039d00860448529107e07fc28085ff0d0e198c34d869f115619544bf8cd5039e273451887c90f861b843868020839f1edc3d987af13a22b9c56141bd8d0a2a242d940dd80aa012c01180dd0fe5067e05e8c76830725fc3e5415386120aec1bc40db907e14cc06d40dd8a920374073c00b0a5e13e427a869516221a3c26184250cd21974066833518c1037650985cf0bea037407341438f6a09dc3d141238f6e09dc3d240e78b3215242ff86870cc613d409180e7084a1a742e28b2d02ee050c11487a30fe223dc53281810dc21c340a940dd9426002c2fa85cf01b9048e2a484f5084a10ac249817709f202f458880e70b3202242ff86870cc618ec34c84610caa0334091854f030623dc10386d30d8a209c4ed86eb0ebe00820c1c4f9017a1ecc3d0827718ee281435287c282bb166447b820702a7276c01041238f6e1e9401e8c7704c2243c3e440dd81ce15242cc80890a0214cc06e81230d3a17145968119045211740a183b511ee12bc0ae8a9882870d4c0a0c1bd02221f0a091c83f04ce))))) (q (q (q (ReplayFast.packedGroup 6 0xe1e24d84af08820ed41d58635038a01ac02280430d0a181424041c5895e110442081c50d650d2e0018043090229640fec4590831055e0fe87cc80a31d1c028869682371dd43f888fd0f890406080811b02ad0ac656c802c855f18a442142ab833200b212fc173052909761ef83e11051088e4a887ff100e140c3f641d98d0a29ac14a827b0d660c6c36641cd94fa169a0e2ca6b04f218d42d48684815b097425940a58252157a051c945005902461c380a309960244052833d038a10141ff80ad00ea00b2056c2df11822a1c039834b001e02b419e82df186207341c48369111e00f20e2c0a5067a0e1c05184cb01220b7c00b81d904ca097c016822300e60d2c0078267175a071412dc3690565088e16f88c083b302941d783870692064c01682df002e0764052833d014601cc0568223088a0aac13340a581220b7c0528059129204bc0e880a30996133412d85f5004226543fc8951131615b2133c3bf007a0f94242425b814a016415840a585be02941ee825b03a22fd41358b5d034624c43f9425b814602941fd83ff07ba133416f801700e602b413385bd04b6062414c800f07ca00f415581d904d61aac1b4838c85570714157425b85be005c0eb8349034609ac40a889f0fe5029644380a3081602b403983870996133416f8017014a0aac0ec834902d60a6412d86ab11d9102e05184cb099a074405282b0870f024416f807d02962522157c3690e190aae1358bf4814b17d401080a484cf024400b82df0166097c22282990691096e16f801704ce00b400b848d081a0efc00740a3812210fc051814504b5028e0518091002e0b7c05b807308c20aac4378bf485570b7c00b826b090e07641a4841102d60f9400740a5932a0e1c3f040a3802e0b7c04880b700e60204051834b001e10fc0a280a507ca096e543803c814b005c16f8091016e01cc04080a30696003c19e80a504b600b2052c3bf0816113434a40a385be01f40a5896c81230b7c1558091014a103c03e80a308c20cf461881cd055e0e22230c5f50be62fd2207c2ab0bea17cc1d78bf4814b029404084c1030e113c088438798161184258434b83120cf461242ab8126029416f801705560e1c207803d07ca02441a5440f85be005c2c042ab814a0b7c00b807300fa028c33e8cc50556103c1f2803d0b03097c2c0467d801a0d2a155ccc5077e2134016826505551216242840c814b0b7c05281d109961334364867d05460c1c19e8937132a2b043fc46c984d617d41a4867d832e0294364867d17e91b2605283ae8cfb17d4158446192a2140c3ff42ab83b20aac1c44445807600dc12f81d911360e221c3c2df002e25b4208840f0296112c42686c900590d2e0078339831206bc0eb42b185be005c14e829f030e062415881d904be0e0c0598093007a024400783e508890ac616f801706720ac4059433985be0a7c0e28189053a0cec19c8327030e2304437801702a205141c382b108c206c40b7803d090a0d2c206846f10610d2e1a58b970cfa21f2418c60f0cee21f202dc2c104f6016a2cac46708e21652412c5bf033206445cb844900591d9e3b386769037188c31286d0901f1e1c164876e892f031c0af82f083e318bc0f88496901b031c178420d841a07e2404c19705ba0a6a3c4c5e70bd21e223fec05915651f661d987068e531ca440585e30fb91ca62f087288fa3175c40247c78b72065401647bf8f5e26943ce47838bb61f5a0e5c1cb0fd51da616b80170b1116ee2f985ba887f0b7c4bd42e185c2271a21cc43f087215aa3b1c22f15b51d8636c8a268eb7175c2ed87dc8eb309944b5426784ce064c0ed47578ba6176c3ec4753831e16e2394c5e70fb11c4613386788e1b051448d45e58bc617943c446e397120cbc10683028db71f3c5b887d08d6b275c3084697925e1d1a2a1c5430609194632887ea8ce324f401646518c7e1fa2321c3cd177d188630f8780842709b4105821305f9187e47a877e8c2b044c1bd45f980ce0a4a2c4c2610b0306c40ec40d181a20c0a11ac67d0cea08d413641258d16240c092457d8efa18743bd45738d2a11445df4571833216e22b3caf915f60a740cc807d0059002e47985bf001616e22b2c5d91559150e53981f88a3f1a6c31d89848a331aa413186590ced13b61328195069112f6266849112e112ae03485190961129632886da892f18bc57b4461802e1182249c5630091120624d8bd888f3239446644758d4622e453040a78c56029a230c4cb15c110a62c08b72882f174c59a4175850605d20d4c5a503510fce2ea8a3887b3168460b43cf84ee32fa1dcc2bf14750ebe16688c0875b00ec214439f89722bfa1a8c3a515bd0d3e35c86cd104e06a4359434985be2d7a0d4c6430352171a179c04303c50af60cb8c94855306442dc40f98b7216dc6418087945a2b6c309405380a603e404342a7889a19f214bc33b17250a0601c8b6884ff06442df425d82e6239a11cc29b02e6213a111c16b001d086e32487e8842f065410b420588d610c20fec80302761df20e8c197157106f663787ce821f0de41bd821b021e1c420d6c309051d061e16c8c9a82a709941c4414d857e1d62092c8eb102103860a7859281b710b412e40a78c521b3456a829113a616c425940558c52029a010c05500421fca06bc425121502ae34189f28043053406d81d100aa) (q (ReplayFast.packedGroup 6 0x17c40c587790efa210c3b783fd0a32030401e418b86a6062c24a87c48317129c575406d84ee0c4c149820305e2010c05e8a33022a0d4c31281690d1603cc1e78059124a1a1c15f88dd05821e3403686e50dde031c26b885f03161dcc3e1849504450766354887c831717c417185b90b6e062c1e48ca505ca02543bc877d0ede2ec435481d885e709dc18982930d1603cc49284a9008e0bcc1018a3305e2045426e80c70de61ba435f42f3808e12a407984430d861bac35f416984ee0c4c149868b01e624940b484a9008e0bcc35fc2c100d90bce189868b088609dc37286eb0dde1b0c1018a3305e20d7426e80c682d30c4c49282c104ee1a1460285ff06260a4c34580f3088608941798ae9040628cc17880430b4a168c35f86c10dea1bac38981690b5f2ac403642f386261a2c079844304ee18cc53586c30daa1bd4375871305e6078c28685ae879f1fdc112c8790cc6189c31783130c2e1a2c406817511da03a41e7822502be2a9438748ed8c4e0c4c34584430c5e185c13b86c30daa136437a87030e261a140c28225009e057c66445af84a20c4c34582770952018434280c7022a16ba406c3130d16110c317861704ee249414982c101e61b0c36a86f50dd61c4c17984a900c21a142d7816986b60d740b4880c8b5f1dac45885af02d121e618986630d16110c317861704ee2ac428986c30daa1b44375871302ea16a4492829305820bca2d4c3130d16144c221827710f216a2100c2010ed50896189827705da0f3c11282008b53136434240bf86261a2c289881b08860c4c13b80bf10f21a1205fc5a90c4a02fa474c5990fe5239e2f8826b05a6076a05fc9bf0c0e02fa43cc4dd139e057c1e740bf817e0bc226cc20717d613622d7c02f018d13662d784d88d4f1a9c43c48e5832e0c1c64a4089811200f246fc3431675167e2cf8af291971a441fd85bf0d1e07142f988ca919b1b0c36886f50d760e5c54a48978c46225a464c215020a00b245dc48b08270f3420943518b72021c2db8351079a0f0c01d8adb1175230e25f84bb00fe2d4a25cc081097123060a484849177183c309846b085d0bee17d82fc91730d640988bf2815b02b42d948af80ee3292455c35713c11ffe44086d90c9e297a25cc29f0332294414e42f380da000417943438a7e0d0c29f8199054214fc0cc84b90b7d0736454853f0a5e06640e685be8b93144c36844078482101a25ec2dd0ffd0ce61ac8954816f005c19c8491099a12f420983a300e60b9405b422b8b9208ac2e2461586b2185244dc2d114ed225e3128943158a29a4478437d8a26255a12bc25706f919be0a486a90cde123c242488f93ca10623afc581030e041c2a346618cee25cc33040458a1a01121b3c367193115f6447875f059215f2447c79905921e0241dc6a9109a0e341c5814f04d200b2363c56b0ada10f441d45e39156194c5514013876a178c33f85b302fe06040bc89d30d8e1b34221843d096a0fe403380129117194c42e48818aa60d6434f449582a21aa42024465863a2ac2054c49500721194054404b82f2012c535487d82a20b541c8487788862662436c52f199900c624d84e509c60d2c0628031083121ae0ca853c90cf2c7c31186cd01da2156327869c90a718c420b87068c8f191c428c3570d39211609d889881ab153c089856c808b0114557404b8cfe1a0c02540c9812a0324652407b899212fc50f805e801f01ec00740cf819e003a064c0c9001d025e06a800e80e301c4007407380e6003a01fc03f001d0026004809690871dcc3bb8ab10f0120fe3c287af13661ef241ec49b147d18d602c8aae880724142a68a490c69030620180c0906f0aa4418c077053920a62a58a9e904b02044b747ff810204723ecc105042a0a641a3479589760f445e0478797721a3a124c2490fb227b23b1c54b1285025604a800e8727054435483928ec317bc49e475f8f2a18743c9420b87121d7c10582fc8ebf09bc11782fc8e67098c609466b8b4a1a140b385c88c2314f4454410380fa040a16bc07d05a20a720e6c1cd0d290ade438868f0d222144084882480ef01dc007423380a60a72050c2ab0535027e1c68393046609ba037c2d717ed010604f80a1008201ba0ecc6750cee12241a887630c21047e33586690b2e047c2c640c197220302053c2b702fe17542cc85b3159e0a4422083b10d06076202dc067058218ac02d84b3115a1a0c053405b80ce0b0456a85b100b60a5407a8a7a8e1b20f430746c9889e130234bc36b154d0dbe01c803b06dd19f619682fc8c6b153c3b0462983ea0c0a302c65506b61a72070c6a901c116f62d189bc8b4f14ec5f245918b7216dc0cc88808b030b644c4884d056112165e18365071d029e07a80a68903164c2c8849109a51186105826e889b131c51144458bba1e1a1ddc4cd002e0eea21fca4714d910e6040840f89920a121f7c17900022b5414680f107dd102e34d822d0d3d101616f888a87ff17cc40e43fb8d1e16dc22788ba87c3152c4e643df887212ba173c01105cd0f76455865308ba172a1dfc9ff0f1e15b21ddc4910bea10421c3c26b0d52225a142c539097d019603284b0839b113c1508983097215120e2c1090b7e113c1d28ca10059011624d8ab1095e082407884410d9a1b0c01286eb0e661d7c1c3804500d60a140e281cd0d09011600180450775) (ReplayFast.packedGroup 6 0x9e413d84b309620ed41d580ef0d660dfc37f825303091fee320868104f209ec323825d0b891f8e0f6853c8de70f342f985b6877b2be41e885bf0532130a04dc09b0bb60ef225cc4c905a212e2063c0c70de516c606385b087b32adc35e43ad85a222240298ab2829b09ac0a642038bba0f642d085e3158a250c08c8726831718340f981ed040600f420f83ad03151dde31687068e8b014c5f841e382a213240f1884d134507c652486d903e1018e3a280628edf055462d476b943218cc3a5ca910e2716642f188528e230244081c4cb02060442387c2290d790c96078832485bf199c103843d0d7101c616f807101651c063f688d70f850b862a4898b174a0b8237cc6130c1e0a042358b5a8de712ec25f83cb19a51b5e06a89ff0e4d0bce06a82f283b3076425b85be8457166444f822b0d790ede1db83b1014e18ac03046c9923e15ac3458a25087a2ea2360c3d111bd1afe37880428393072440746a7864231aa303c2c913e1082e0a882d1064e0d841c686a90415180e5df869510d616e22f2c2cd091e12241b3883a818b09ec0624597910226c436c456983e61b5a083c1070b2d12f60a38093017110fe2a5869f08162d1427281150e4d010e02180e5018903fe07f8158815310fc22580a8812f025c17f447f9102102c41341e7835e079a0dac98d08fd05ae0b581b4874b0e942db44638ad20dfa030c06110690b76231871081af234c3fb86a70fe2190435388d312261fbc29780d710d90afe15f85e48207005c16e8103097917e636a87188bcb05fc1484141863a0a5453780590b660ea40a040b78bea02da2efcc430912123c460803c855f1b6415745c994921af2236c107068a0a72095c12b08d903ae36a80ea8b83062455c45b1801e12fa2d7c5390d2916a62ef87d485570aac6254287835e0a1a2c4c6d9148914663ec85be898b132c26244a980760b4c1b388b4859f065c167894515f504860c48120892f2be40684351842a0634168835088c3189431186cc88bf13ac27389cf0a121b42202c19114cd0ff6583892d01021b245d043cf884618321dfc84f040e1d921c9cbc307150e262f289c10f250d46039829c862708bc23042f38816247c1df42f18f1a17a43fb4293845e0e22112c1971049088e3f085030fe1080e0fa81ed012e032c211802c84032ddc30641e38a6e29720ecc34309860f4453a82a0834b09ac16f8b5c8317033c016417589922f8403f85a682d3065c06d414d8be22342074c0811686064c5f040db867a3122063c3c10975002e2dc800b0ae216dc0438351088e320c29f81768017002c41040c1841e14f205fc2e5194901b64fc81a5113e117c1f14063956a15b2027c2db07250086016853b11290006000831300421a2c1418493131e0124060814c80030c4c010868b036e000437c802f85761f12000c3130d16110c036820704ee1b0c26c86f500010086010831304ee1a2c1e7802f0a3a03a406082ed0f1a0d4c13581d90fe100be189868b088601b410382770d861bd40318049036e1364000c685052600bc000815f05d60bc41ae80c6805f01b410383130d16110c36a87130da21c0436186f504ee061430e81e3009e031c01781150401018e03683130d16110c10386cd079e008413b85630d52054406084d90d0a1e3420283530ed622c40af84dd13a6148a010c06d044a0c4c13b80210efe05d43458293058223540318a57040e110c36186d101b6148a010c0bf009206dc010829306261a1c3458223094e01240db844300da081c13b87770ff60b040318a570d861b4406dc1690dea1c0430e82f2804302fc02483130d1601b40b984d70042036c2d585c10752080c0c588630036239a0c5c049036e0c4c345844300da081c13b87e50ee6062c4ac82c114ae206c36187010dea0bce0c28a91092d036e26b8313017e1a2c0368c050bfe036c61385b10316080e28b88ad0ef1062e18987730582295c0b440db894e02fc189868b0a02301406d85ff0092008426b826b00da05cc16981d5035e00fc3ba816986261a2c221806d040e089413b82c100c61b0c36a852315d21bd4389817903c62a4406340bf840602fc2b183130d1603040b4814d8df205320b4c6a9056a05a43c6414d84ee01b4189868b0886136434282070ac60a3c25482930a450306036820706261a2c221822504ee05343a582bf11620a3c37c8ae9018212a40c542038ac601b4112831304ee1a2c2218207040605343a582bf0df2180c574420384060a4c0108776852701b410383130d16110c2d485c8840701b410383130d16110c13b82c111aa018c29185a90da102fe101856308a601b411283130d16110c103802105e6129c1498777017e144c57486d102fe16a2149c06d040e0c4c345844304ee0b0403182930a450bce036820706261a2c221868704ee210c16088d500c61f8c149c9a11441080e24486a900da05cc189868b0a0225cc33a82690cae11c460280e10406170401683cd12e9080e24486a912e6170413483d10a760384016418b89ba148a0b4c26b06ce0e440a48387007a006c2c4406d84ee0c4c1498925044a1a2c22180f302d216ac179806d0d862ba437a86eb05821a1430382eb05e2045402185af018d030613b86850e96181c3b5406d84ee0c4c3458a3300da17e428b84a70c4a07fc0b483cf124a1a1c15f88dd0f1a))) (q (q (ReplayFast.packedGroup 6 0xdbe26189d7010d0d0e53a833307a214642614271873e1e22110c39f09f907661a1817704421a54014802b0532229a06fc0df03af1f140d8c2c70ee9037e4868541036200a415a88250102193444d81d70312130c22383c505ca329408080b3038e0acc653836f01be157c27a41d7921a150404081bd104a05cc360864d0712130c1d4844703ae1f2c61180870f99075e162878c837b0f2c26241b1887216bc19984750a7224340e481b10fb2065c3b884c3058e111c0de808717a506c6486802900560ad40e480210b5e11d40d881d90b4d06c600d85f71216075c0d882708ee311d43bf890d005200ac0e480210ee2179c2d783330a7205cc3ec819709861dec1d4885a921b0ad453a889b053a0a6c041802d03260722485c01b0bee076a481c421001d23fe21c86b117a104d609a824a91f71f6c3a884fd09f2111c2ba47db897e130c2bc844709e9167e3ed87cd10061ac4331859e84bf097c2df48f790ea14bc47b88fb10ca1a7c34e854909ea0e7c15648fb90ea22b247bc52f16a123d621584f4801b003401d8b0503f117d64d68806820f00b4336829d09a6041a0eac1d303aa17d400d48f3979a003a151c0870f120a8a476c39f0c25239e47089850bd52386212860c91bf0e7c65148798e1a07b44bb858309e22eea132c51510f1085e132832903da085a468ca2d007a155c27a48a1885625dc45048c18066155245ac8b50c1922e63068b87116b0e7c01648b197fe22f423748ad8a5e1a5212ac47d04aa1592450c411113f10ac44ac52b09e922262a7854d0d32199c65e8a2b127121f61cf84f48eb30d0433843e38c82175c2e28685120a127424f845d0a9e0f8a2e6c0d309f916ee2978c2c889b10b4226445985821dd213ac58305fd06ce1e6848b08a210843fd830501b217ac01e85bb036609d412142c3977e0bfa0dcc501151e149a0b2c0330b42117422c88f10b9a18240f08165061a0d540d582c303720de2130c5f104c219da237c5eb09f111ae168856688231494294802c87d7104423783ea87b7006c3ac802c81c31aa4244846b01c20f6a0a6c6a9029908fe131823f0cf508ee131823b0cf51986244852b0b2512162f886a904d6052446884848863152427c43a58ec215c45ed4071829601c216ec5f1117909062f886610cee090411d82fc840b17c445e820501a617ac1d285b70f8e113c27a42058be213e427f85350a660e94218820505ba00b21d1caf50b7216fc06c85eb09e217cc1d18c850079217634786910a662efa21bc43310ba10da43cc441096921b60768ac4908714d4421486b8bd613f20e6c1cd06660a7414d80530e15218e36080a090bb07745df82fc908f152c3644413891a104a421c53300591c2e18180d102d9175619c8893104d166e413870b0b36211c4708005073a23c42e685d50d7920d635287dd8d221a3c29988648f1313d466184fc8803278c4938c5509f109164f1844713ae091427c8177080203ec495473b89962252362c5430aba13e2326c333113517b63c487970bda1f721f1c3e30e6e1cec35b81a90d8908762d0821d0c99192e2d0864b10b91fee2db85bf0be61caa047c08f0079068614182c1034200043c047ef887a199a2ecc5270d1d14760f982fa849f17643fd4249849e0922036c5d500d90fbe13c83ee809b1a0c026445f8a3a117a0c5c98503151586074871089af135c2b0454589ae1512217c4d7085d037e26b80de8ab7135c2ad44fd89fa1fba27cc4f90fdd17ae5ca87ee8ab331143f74427884e1fba296c52d0fdd14c629887ee8a6b14d43f744f189e21fba279c4f30fdd13be27787ee81a7034c3f740d981b21fba297c52f0fdd108621087ee8a6714cc3f745578ab21fba295c5570fdd14a629587ee8a4f14a43f745258a4e1fba216c5250fdd10ae21587ee883b10743f74425885a1fba1cfc4250fdd09262f5824880631434018406d800a01b2054c39f01510d2e286834a824b1a1c0924821862a252a15cc2b91171008626380208f8f17c43e3422186860882303c5ed0c0d0ff616d83fc859f17bc16740b785a202da371c02b0dc5039e16880e689db17cc27647698bea1da2407c02f0f4513d627a87ee89ef13dc3f744ff89fe1fba274c5d70b8d061e016807718fe061c0ce404d89c613a408b804c88bf04e42b64257961e095a0c5c18b0c1d0dae0f9836b1811073619981cc841b117c28284e682db05b410645a98b521e322c7c7c30a061f22233c47108ce163a406c9b108fd04ce099835906f51d760bc8a5b0942128c35b854b10ea1a6c329847f14621eba063c53f018d18de309860f08d60bea15dc2bb1509167e4e18637155604e43ae835906ae28a401a422189860f440bb40c38576235c28e851b0c4a088435c833906ae030a1cac60f122a18343a48c0c8637174c2cc82bb174e2c3c0c0827b0d3216cc35b83951141023618d88e317460232158cb310db20ac421dc91f08761b32158cb2f1575039e53a82d7056102861688a7505ae0282056c0ad0b3e0ec407346bb8d2a129617e81ed0a7d0fe613d86ba8187030c2a688268187129434d405b8b8e172c2d183e280ab0ed42cc85d308fa23dc0bf818102f201541fc805b13b6030a12accbd04a91bfe11487268d6718343a486788757102c36b40ef864e0a8414e82d90339007e15d801f063627cc03482950d06) (ReplayFast.packedGroup 6 0x1a52032c49b0aa2268428780648117012404584470f89022e3e7837918c502162a987ef14e2191c2c440498eb600fc04287e10f461f143fb87d50fea18642d0888b11f2096408c8048810b308401f87e1115214f40dc81990ff90126323801f0c361c1a01fc7c5010a031c057808f0166022c01f8161101e048c3db8309009217c44d5828c811f02cc042852f011e04d2042c0df015e02cc045803f01fe152c096869f0ee2021428f83530c760cd45df8337114e258c2f884fa825b1d8c3fa410184f20fe207fc08b0fe1037e063803f0166203c2978695060e2efc1e884c300b2097a063c0b30f4502be045803f0d6211e43c380af06aa23dc28c40af8f6e1eec3de863f122614bc347403f811600fc3ed80b3007e14bc04781350f89023e2a487a30f8a1ed427c8355033d021634f83530d7500fe04280b3011600fc2ad87710afe1e1c04786b10686031c34a8bbf066e0f2c246815906de130a001c003073a264a042c08b007e02bc48380df0a5e02cc4568bbf066e0f2c39d84c30ea2021436240df8a5e1e1c358869502e22efa05ec5eb0aba150a057c52f01661a5419a8bbf07960b8201fc0af007e022c059880f0f461dc41c48cd5197608b434c80b1136e050c3ae828d05220c1c07886950a0214fc4ff80d503fe1c1a058c1010f9102be05e852f007e037c04580b30d1e1a5418380fb068e24ac107821504e2130c25d805909aa02bc058860f0cd2076c5038b6f0f36203c14a40bd807e14bc05e84c313ae300c27a40bd8166203c2978401096e14bc3d187b504ee06ea047c52f0a7e0cd4045838906a6129201fc03f0a5e14fc19a81ff0a02022c05984a7101e1dc41c4869906a6046c04c82ff017a139427384a30942116c3d187c50fe21f543f9847f136e0fbc35b403f81be022c059803f0d2a2efc19b81710ab605c41c4877106a618ec4c283cf01fe12fc26184d513ae112c35a81f305f20f9c6528473011d03fe4c2805f09aa03fc3a88b33148612ec09689d708961ad40f983e704e505c61cf84fd00ff239c06c8bb0807f02cc045868f0d0e01fc3b883890d3200fc26183a90d2a2efc21981ac807f022c059807f07121dc434c868f0d0e00fc34a8bbf086605c41d481ac82e30e241a984bb17f202c40d1403f80b2022c059880f00fe0e241a987710d3208b431d80df0d1e0b8c34384d50ea212ec1d482ff060a0c1c5df833708660f1422580850a8600fc11786790b9e1fc43f98c290f462d142d981810b3e0a3c3008683132501fe04580df00fe1a545df817109860ea44eb864d16a6112c27a82f705f203642f5855d196607ac61581730eae30a461b41eb842617ec33c417181161a545df84330d1e02cc34381710752275c27a8549035b1d5c614880f0fe616cc34d8207170a250c2cf417182e212ec5fc80b119120d4c0d1c2b303461d5c617417189aa1d4432684ba80ff034c32684c3097601fc26a40df81161ac406f81710a5e14fc6478691041e1dc431d860e82e3022c5a840df81161ac43c3408d8f6a15fc488408b916e022c0468539098e12ec1e0828501be01fc02f8021035a1a540f587d90df205c20d6c08b011a323a06fc28500b202cc0d6408d8a72131c25d83cb1781022e66c808b0a7202342648794811b022c29c80b301be023434a8335177e0cdc1e885a7049e130a046c7a3055a2a7c62c85510aa60d4c3e287f70fea1dd432387ff0b421b4c37684370c360234366408b8116132429c80b3081e12ec03f8245191e1a541a3820f04e1091629c808b099212ec4eb840f1842230c122408b8116308405985390b5e24d41a784c317362f24411434f8166022c2d78935020a2ccc1ea834e835b050c3d184590f8a06b43da434f816614e404581430f4611643e287b50612303a07dc10501f6130c4eb84fc811702cc610853901161d4434b824f0976275c1a78b8d007a119c306434f8072328a127c7870a72162c2c3857906dd022e0598c2101be14e434a8bbf08660cdc2618b5313ae248c01f87290f460f5c34b8ca50116025401e87d50f8a1fdc3f9877511d2114c440862b11c6093c2de834e87af275c1eb436f8d2a0cdc5df8751096e290c34b8573083e00f41a2c36d0259037e29c80df0d290d0e39d8bc084e3275c30942459246017a063c4bf0d2a041419a8085018d055e27c864d0ae9037e29c8bbf11f6269a059c7c50bee29d42a080df037a02041a18333104a0dbc2fb8157066609c405941618a9604d64e687b482030d543db40b381be0b4441281570bee29d42a081bd01020d0c1a2833311fe04d426182450c9a13d40808b670aba24cc05982b3038e00720abc43901bd04c60b0876481bf1f1406f81310bee0ccc13840df826217dc53a885b07961504199830701be130c3c4839f0f8a33441bd8ac502ad216e09885f714ea0ccc26a81350fb71f14138ccd1071104d62a0840104e212fa098c475026a04c21bcc3550f7904d62fb833319ad04c62fb8a7508660c1c06f87db0fee1dd432287c506f20dec09881348fb7318c53a854106660e7c3c487da8803100425f47db8a821f6c5e847718d361b062a587f08c9b13f44f184f8895b3304256838888031e2420084ba8bef226c34a85390a5e140408dc7f10a96046a28cc7b714162442262c7f50fee111e58987b4884f109c44a438990ea1fc20dec0810379)) (q (ReplayFast.packedGroup 6 0x1f2404ec58f0117152c24d80d5015612bc271840b13620e5c4474061801600fc3f08061007e002c00f87e1011602c41c4408b8016126c00f8333115214042588059053a0b4408d406187c2010a005c0150092007c01f80610302002c04e8a07011502760c085f1117a03e42dc85b70ec2021c0ca83c30f8e10ac29a85590d2a05ec46480c90abd022e024808b0029002e15b800b0bde24841cf8c8302ee2f740bc40618f8a012400a806106aa022e0c087b480c3012400a81810bfe037c0468061101e022c548860502b6224c2ea86e701661e9c587809c81171ee43cd8b0f1556174c025889306722c644fd406181be0234024801503460b1416380cd056a0054030869f0a92244431d88e1011614d4299868d005a0a6c0c98351039103360c087850eda039c1cf819f0a92033435041a3850606043da89cd1522056c30288930a92022c29a8533005a07fc3f9809d8db21b9450186cd10ee02740ae419f8a66022e0458176830301fc0c0853302e1060634b8bbf05fe0c0c1b681ed007a00b421585350b9905ee04584f902f314d4016415b82720c2c1bd40ab8a2a0f7a00ac01f015612b400a41338fca1f0c1f087b281570b8c00a80ab02661d8c3e680438a06152c40688810de2126c0214133802a007c506801f0ee102ae00a801f007e1f9410d8912802b1fd42d08014814f14cc34a401581be029c024801f0266203c3e28c81128615243d182050c922b1458c8353023210dc3f8878d0a9a02ac2ee88270dba1ae447889f90d960052099c7c51902029c00f803f115214d4299846b005a07340cc83ad06a62b1200ac319135e05ec126827b03861cfc12e8014821f127c24e86cd15ae1cd44e9884f00d9010e258804314b1029e05388ce8213250c40140a7803e1b04046854f0a9a1f143fa87f3185219242e985c5110a2b1458c891114ca166c373872e811b007c3f8408b8a6621f2024c08b003e1ac401f8049056e1a443478109011a18ec05387c90f3a244c42e87af068e124c10a88ca814f007c358808b0092023431d83fb0b9e00fc15b880f0d1e14043488109060e1fc40998913122221744c087bd0f360d1c05581ff041e085438688cb0cbe20fc10c84771515023634786910212183c306820f109600b2024c01f0d6200fc02487c30f921f3c3e58a35105e01843ce869b00aa22742cc80698a9e153434e83e3045209dc3934049902a007c01f808d101e01a4053810f0fc201243d3869b0a9e1534055869d163205e40ad40ab815612aa0bcc51508f62a2a0adc707049632f418c8462809300fc00f808d101e01a4053810f00921f82087c069102a1fac40587ab0d3616642e2804b0d3a2c645328a01063612ac4cd8a68814f1904046801f13ce00fc517880f00d22054358880b105e029c51e885d0f79029e32a86530a9e1a640258aab161e27ea034c8150fca20144ee88010f4a191c0258599183221842f1869b06b2091c157818100d2029a046c01f0d6200fc030810f011a28bc489408d8d1e14044ff808c821f007c358806113ba1dc2072c60f0c1a1cac64185be8093007c358891300c2203c02487a2811b1a3c030850106720f842a589ad14b21afc23f408b8f8a007c358808b10522174262408b803e0ab448886b1007e200c3f288050fa2325c28c861b0d3a23e4323863d0b4221c41a9835908ba299440787a50dba1b9c21b81e114d218244f9839d02010186348868f0a6629d2024c5e10c56191c19c888d0096209c4fd8a010955011e2e9877a803f1f1400f808d15e2011c04584750bfe01244408b191362209c373806106aa1e8c059c2770612224446e4061893611d435187b90f361a3c53580b300c1000e36e882714d6174c15d831b0456000c0804047811611d42ff803f0f861e8401787e7129e011a045c6a301161762023caf10f660d5413b830911ba27344d28b0f18ee0bac1478179008e1384072810e82b309341038b4a826b09ec53d815b0b650236046801f15e21a8c2ec803f0f86126c3e685a10269023600f8af1011904d623a87be8183174c3f940618a0214f40dc84af03fe0ec4030408f88421142045c4750d462bc4348868f011e24d4045853c811f1a8c34780c10d21022e10a870d0c260714217408581b2155c27c40498a4e220a00fccd9026a023c00f83ed0ac6022c024819f0c761fdc34e87c506a602144af85f30ce200a4301408f8f8a13143e2801f07da158c06f87f7011e1fd431f8085036e18fc24d88810c8e1a6c2a886dd10b216842eb885702b2171a042c2f10f1a1a6c32282530109023e09a801f0a4e196c63183531152023c19a8bbf09160f340d9841d08a1067e5c3860f0a7a1fec3218694830322044d886470d7905ce08c86fe82cf04fc5984135826a33620b0c54911e903fe3f780fe826b1f143f9813501be2f3c3fb87a3005e178434e864700960d644748c190bc61af40bf83b7143905660b381aa826b2f3c610869d06a6257c3084049866622a43f18636803f1f140248c590fee007c320857a803f00fc1ab835906a6158c04586410d361f543f085510bce20f44af86d3104e14f437d869511520c1c3d1802f003e092c16f8b1506fd04b62ab803c81ff06d433340df807e1f82063c563153902ce24d89de815f065c2fe408b9142149c04788d1073e2efa024c049011632d4631408f8a4e) (ReplayFast.packedGroup 6 0x7c5318002803f000c003887b189a000c003801f0be2012200fc055003e001c0018065070e00fc3f080150eae30a403082d30fe61ed43ea89a50f460cf411c4065800e015400f803f00ca283461d882f043501960038771007d012613580030d4a012443282a70d1d012645f8002803f001c03080030d4a007c31d80490fb9007e00f800304d61a9433d894d0e921832030c00305a60cb41b087228093001c00f800314c6015448980490fc9015600188d3000d0126489880102461664576404382920da41c8403f906a000a011c583071d002e16d814b00fa02ea004c3c90ab1001e00f80030046001c004833d10c60ebc06d80a100b206440cc80730016029c3f08771135a282a005c695079e014442140098fee00fc011801f001201d4626801f004600fc004807507da03140058007000613b442180650fc21fd40a1804280130314005803f0046007c00183710092281c00485ed0f621e1423e89a900aa1eec47c8259111a02c2024c00b003e031401f802300060dc40db8061055a01a434d869d0eb60122034c00306c21c6c066865b185a210c29984ef032a2c240f483a280c30184094806580061a54432833f06820e7c45a8ca3050232cc47a405580c217f407c400b8fee00fc00f85bb189a008c06b801f00060dc40db83ff00160ab43f888f70d3602ac3ea403f8fee245c062400b87fe1d6a004c0750015001e3fb8023003e000c02a800702d20ebc06d82cd00a606440cc8009108613f427c8469014a15741b380568013000c02a8007075e014c38d802301b606640c88059059a007c004803f122626b4328403f90061de450587e50f6e126c258869b0a16186c03282588013000c19e8695172e11b42248544800f007c02a802300060dc40038009140e037c01f83ed00ea2d643cd87b70c7e01a203ac0030e36033406c8c2d108613c40f281e9007a17ac1f28964807f007c02a8009140e001c01185ed00162d64649879b0f6e1db43c287b10c7e23e444688c508fa153c09b82490ccd002e066872b14a50026003801f00aa008c0018371036e0ab401f807507da0024059800b10321e843d4879b0b4224141f1854f0a9a09f42e48884801701a413b800b01960b0446a8c63061e0c441ae835b120222344fd816307c5032e021877c801709dc3f4881718c6002c482835d06b615343698885142e1af2034c7bb0f66175c2d08069110902ce40187d10f6e1684482886106ba0d6c4634075807e001c15681b7003e015400183710eb6038c0598c63120a0126444847d133e072c3cf87b104ee010e2d083e2807f008c00381b7003e01540018049001200fc021849b1052200c0918856801317cc00182d3065a0d8438d80cd02aa12a40a981f90ce206bc065800915a5012615683710eb6244c40187a50fca23e412c849b0b4226c44428553134a1bfa003c01f00aa008c2d580df00c201d40248a0719261e6c3db876d0f0a019c1dc80e507da099407386950a0212d442088d90732001a073c003060e21941e6825e81cb1e142f4879b00ce17fc2d5868701ca1ec431d88c508fa099409b8cbd01d501d6030800305a6039c2f985b9032a210c03a40e780061f7400d80e70d2a04a642185350a6620ac64183d30c1a328c1408471168e13fa073c00310ca0cfc1c288ed073e05bc04381d281bf007c02a8223122e1de43d289d50fc9015601181d901ae037c1568b270a5e13e43a880550985038e40187d710c21a6c08c8c970c9631f206fc0df0a96035c54f40df81ae007c505877080eb1d6434a405580060e6c27a40238fee1fcc52080550046000c06d83af067a007c16b889b0d2a01d438480df031a184c224866c81bf1c24039819d0056184c2a2842480eb000c19e869501b60ebc00f80e7031214cc03983cf00a318ec3b840238006015416680db075e01d40628c5906a6245c06f805300a22ce401182b30a6a002409484f880a31c2402886f90565037e001833d115901d60018055075e0cf403a80c5122e035c02980e302f5033600183610cf901563f98a410fe6007c00180c501ae033450381b706e2037c47487a304ee01541f140df8f4222345248a910dba1ce436c87150bc228bc4a7869b0ba2095417489a4819b035c06280cd00060dc43cd87b300aa166444e80698c8201a434d40d781ae000a066c91700c1031600f87f08167000c169832d06c21c6c0aa80d302a6029c01640b18a9e1c9a055c47d1111027647a84f901b200f2030c061000614d4299802d011b07b443c4061966e000a024c7550f19010e15688170fd2311c3d0890504ee15442a9868509be20e4524860903be1af201fc7bd0f361eec3d985d70b42241424d86850aa2154c13c88390e1e318a00fc71d0005005624d87e08017215c3f44003807e018400f800b009200542ff8003011a152c43a869b06a618ec021809d0266022e281808a813b062c16140438ec2258c2f880e48007203c2ff87f1000602743e140038a9621d444083e100861e843f3800313fe23f42b6847f02720dcc37886e10b3202ac341818281571394062868480070f8402187e70f42152c284850500061a0c26e84db0576083435c83ef108a11fa001c5050a120f8402187e70f4222042a5840b10ea253c4d8880d0d0a1b8435c827b159e0c64001824d0add018600580150bfe007c01f80610f86)))) (q (q (ReplayFast.packedGroup 6 0x1aa40aa848f07a208ec18084c282ab2f0c01681e505f504be216852b09ea1074070407980c601e4036412b84d605343548bc30481030e00087b480f309ac2f8814d085a2454169807902a2053c1ed40798d5219841b3839080cf0dc4097849b087d018e3f8866300da16ac03c80c306e2018c50380790cc6057403387a501da1edc0bc812f0227143424d88d90089019e03c8063140e05741b880670256038c5a285dd0336044a033c07900c6281c0ae837100da16ac33180670f46145c3458307041216ac4ac815501ab0dc40bf40678a2e1a2c10489ff01aa281c3c2879b0bba080c4ac8ae908822cbc25784b50cfe019c1458a090f1d05761b880f50fca1ecc3c582030fd20dc4084812e82ab198c2ff8ae9087a11042b584af0a92126c0c140638fe2198c036807900c616ac061c0c3007e01b42d586630a2e035434589ff041205543ce8b1f1632219c36c8ae90dca110459784af096a04ec0ae415595521f12061c7a101ea1f0c0aa8959168a0c740618b190672146c36c8ae90dca2cc4103813b1699018e03187f0825f0d840ca406380f206043f082e306e2198c1b0819b007e145c34589ff04121e8c3fa8307064605cc3118c5b004a176c097806283370d842ff808b032b025c03f863b0ce61a6c1cf80de812f01fc0f7860f0c1a22e447081f308560cac04b418380fe13fc215827483031ed43d18001007d02f634d80bd0d3d03264ac846080f3032403c8a0700da1ed43f881810f8a00fc3fa80c30f45060608083950c76196434d869d0a92152c1a9809d011201fc57a40c980f2281c3f8806d06e21ed4064817f8f1a080c3fa40c98192032a0bcc80304061e42089c173022504262a58507075621d2064c54b10ea1a6c05ec51f06a618ec5c3818b0336229c19582fe80f31e8c01f817f02f201b400087b5020217c40db807919121f14084835311ae140428388b1117a2ffc05e40798be216dc2dc8201117a2ffc1e88195176200b403c80c882ff24540364109941a04243c188030fae1f2434e88850232192c18e821d07b105e63d1803f00da05ec0bc405f8be222f45ff82e500be32942db80cf07a21f1a0bdc5f10b6e22f45ff83d10f8e033c3394179800205e42f885db103a1ec20bcc26b06e217c400087b7168a05cc3dd85b7117a2ffc1e8881d0f8e01e40648bb10d6505ce562894302e623ba0bbc42d016905a61b082fc803f1aa429d82690652007a001c0030be9058e00181a082b7000c5f1415580061c020a9c00307f9052e001875e8287000c2be414180062e7a09cc00313d104de0018620826b000c36d413380062652098c003042104ae0018c508253000c2bb4123800608f208ac0030d59044e0018810821b000c355410180061aba07fc0030f0103d600187ec81e7000c40940ed8006201a075c0030fbd039e001854681cb000c1a640e380061e6206bc42d019a02741cf882c80eb1b4451582290e7201d2066c42d09e901b603687f281431aa4066406d80d2035c03680030ba602843d687a50f3a18cc19c89cb0e25028600187f90ba6198c31980a10e261fc419c87c48143256419187c90d1600d40bf80a081af00fc3d185d3000218cc03684170fe22564389854f12861a7c1b886d70a0e1fd406b87b481bf152427f40db885613fa06bc07f06e21b5c28082210ce5032e03f8673011314b40b8406d80d200fc03680130112198c0db80cb085a00d43ce80010c3a1ebc3e680b5810a01fc27c85490a561a7c2b4803c806b174c59a86310c6600d4089835913de17e412b40358ba616642f18b350e2600d41908719016a1a2a065c5d3166a18c431980c50f89022605d806d04d61aa401f8013019610b43d1800101121ed2065c5d30b3218cc2f180b10f460df4429810d1762032a066cc430bbe123c41640cb84d61aa43da836b0bbd02c60588317159502c631985d30b32178c318885313422b22044c08500fe2ec427c84fd085214ac1cf808880db000c01f80bb0f462fd45d5801300da18cc3c6817f016213244ae87130f8a0ae43ba40b182fe05043e2406d8f1a2eac31885990bc61aa41b88663000217fc253817f0f6a01b42fd87d50b3a02c421680cc816305fc319837d0d9a1ae439e8717083202c40df406d82fe28741d486310c66129c1f680cb06fa1c4c36686d10aa61cd4398869f00da10d408a89cf09d50336042807f176213e433b852b18f1032e21684c7097503162cb8acd0d9902ee602803e8167183c3b38677045e09b204bc097007902c6318863306fa1b0c37a86d1000205fc2ce801102020fbc15f828d139e029e3448a94814b220432788510ffd028607980f50529001e0a7800680fb1aa416a815109921ccc33084bd007901d62b2805a80d3000c5fa406581da1ae42f1845707ba1c142d28a71035500ce34e8119006628ac114866709d2172c1d0850d0aa901860198a2b01fd004e0018bf50fc21fcc01f80130f461fc428b825101aa01563198b4510a5004e00987e0809701fc5f840498646254c34540138fe61e8c025803f0b321d5c128804914d6004c3ea404b8f460154030803f0ba6012a030c02f0c720fd41dd81a50256125202ac7a3007e174c22c804b80961664024c63304a218c436689d3026a1a1201fc0030ff1008e2d982070261001e19580228007000c38e8006803f16141c74007800e) (q (ReplayFast.packedGroup 6 0xaac49f8836815b000416685ef055215c42db8761005a0f0c42688308157000416685ef0749029e00082cd13120aac1e8852d122a0e0204fc3150d9a2ba441088548137000416680270676073c15e809e811700ac1cf8b968067001c019407d800218d45804075807e01d403e8cbb10c232ec3dc87cb0116026c64f40a190c221fc045809b958a2c3c046c44315d101f603a85d3082e18cc3da80b100c601f2045c35513dd01f63e287f1061a0d5430a80c680eb01d401f40798002131c2d8407580ea1fca038c001085a227c1b382cd10760004296807080eb1ed403a80690002174c31980630fe20b34021826b0fc214843c680010b32174c31886330d9a043c05640758ba602c43198063180a1fc4216807500d20004602842d113e0b34021883b04c60e7c01e8557019901d61a9836702c21a7a038c39f0f12021c14f406f800e2ac41928aae808700042f286a9059a010c6028bb10cf501b63db81290f5e2aec363405f984e327a024c7b70f721db459a86310c662d1419c813b15761b6421d40338a0e211a017c7cb0f5e1f242e9876a800f0a0c000c03f0002203c017800700be00cc2b1862f0c82175c430869b00da0c7446b8b190886012458f806f01ee11540384007800e000440c879d0f56279c3d0862f10c20d5c3168b1f00c901c62f18a7109b229ba017c03f0f46129c0198563000200bc036805f0c5e235c2218049863a185432386410bae0314024852304a61a9a024c0c50a460124340827909d2178c35e406d80021f12019c03f0f46017c000862f0fe21f144ac8647067200ca033c525073e2284468406183fa00c2019c88d0eed005e3228776800300fc3d180610186019c160863900be000400b877506fa18bc30b87f50c4e190417185d70ac60dc434d869d1362154c3938a2b0fde1b3410b874d006605d43f040618f4601f402f800100ce0dc42b1806d0b560b8c1be85d70c5a18bc30b864110c2191434d81190d721b3436a86d10e4a209c377873d0e0606a41148061139e13a40c286810b460a341488419014d019e000805f00fa2184320869b0c2e0b8c2b1837100e21f84037806680e3190434d854906a6035c3fa406f8c5e18b412886b880cf0464392874f11820d7a030c5d70c82218434d855306be2cac0d3806107ee0fc42e5405b810a227c01e4001807e1e8c0008a0700be1fc41b885d70c82218434d854f0a9a18bc4ac862d00ea1c9a000c1b700be1fc40038c590c5e0dc40008959111a175c32089050c5a153c05586b90e4e1cdc114805a80bf001c3fb4017800e01a2009cc590d361fdc3ea80ab0fe1001e3d18017000e18e401780130d5209ac15a805f029a058c1b0839280bf001c1608639005e004c3bd82c101fe0ad4354863904d6010c0b1861d06c21df45d880a080271aa4135849502a20d9c4b984890be2004c26485951885005e3d1800705821dd404d80070c72203c331805f002e019c03c83610fc21fc401f8517022633c434581dd051212c425a87f50faa15fc33f849d076603243048b4512d1019e00382b5101e18e404d801700be133c03385f104d60d843598bb10126051403780b9038e16e2033c09b002e001c31c805f0be203e200bc03f000e18e43b4880f034a06bc04d84ed00ce07e400b805f0be2198c06183610fc2044c17e85431786036413385ea80cf18e42f8826b0692005c0d284ed00be032c07680f500e20b8c046850300cd01c607a85ff035e05bc0458070819718e402f86390be2198c06187e10226023604685b680e323b4043802d084a0b94038405f80be01e204dc007101e004c01f8c0500020dc43da80cb02121fc2031ca190e95007e28387e4800f001c031856300da16ac331801f025600fc3d1813f025e235c286809a827f1f1425385630b56198c04dc31d11ae04fc288851313622c642cb872d0e861b34241820716621f5404d8294827f0df446b88811632165c28886f702ce1b32095c01f000e01b43d1803f0cc624540978465025504be08987c281c3110418f8ae8817b0b9c00881a70382172a00fc7a30302001c0318663007e0384097806d090a0dc4171817f06ca12140a486a9017a007c0aa88da81c3001c070813f007d03860c0806300da05ec036837105c605fc5d880bd028e2e1c30685490a76107c0704155891e19bc0c58672828f2ec401e858304c6028209fc663025f044c3f0412b922a1f82069c68b062a0c5c574409d8d160c5c3028896811b0f341e18bc30ce605a406981f70bd5001e3d1800700c6023404e803f0ac6198c3f087c5063a094446b8b190c2a110c3fa86490c4a250c44b881b08c221b436a86c30bba216436f87190df6059409f821e80f71f0403d87cc813b018c0c0808d007e1264450803d0aae027206ac697007a155c0a38093068902763e288d70a020272046c06d00c60604046812b05c6035204bc78b04061fa2046c8a10b06025c5d880850a4a0234208407b8bb616842f18172800f001c031806d030200fc3d18177122a04bc216807b0b521f143ea87f50f1a1dd42bf831d163218544788ba313f2097203dc07b02ea1d4c0c785cf187104be0bb85f1085a021445882dd17fe152429585eb0d3600f40ab863b04c101e6061803e800f00fc031806d00f2001c03ec0c30f45001e48a801d0d5204bc2168085007a098c003807d06c2) (ReplayFast.packedGroup 6 0xb24113404f8002002c0098009056a013c00e807700be04342fe813e80ef00040a8890880bf00fc0058371002604bc05d4013807e000402f8063057a2134009806d801601f401cc03902b5017e0008063057a213419d800b07fe02b2009c00100be002c08681b706e2002415a806d0eb6018c15e809b109a02b45aa801302720ab4097808a80db000403182bd0de62132031c00b00d1017e000800b01221d6c0db837100be0af41128307007e004c4ee8ac1145d017e0058133027a00fa02ac8af0001011e02280330fc9008e07182c901fd002e005800900462ed2017c0010102226c412821517c1008e01f800b008e000402a81b7005e002c3318099016e02843ab809300be1fcc0038b190b3218c43da8355061a27343ea87e1018e2c7c1da811700460bb202fc7c1000e1ebc3e587c30b32213c31886330a42222c38983bf134200140af869f022e0bba02ac00b005e0004074804783ae0022017c00b005e2ed4004402f807e002c02a800100be002c004886900921d5c388802f058e011a024c001009201dc5f4889a80bf002c03c805580aa02842e9805e80ab0004005805510d2017a02ac5990c6618c459a85e300da018c3f84049801200bc163804900aa1de203cc001001600244348071036200ba038c0010206226c41281230282064c07d802c8017002c01f404f8002132c0a9400b809e021c3318009001602e4049400b80e2021c004804f001603dc04f80c880e30004005804f0132078c3318092809f0004043800b00120ad42f280d700f2013c05880430556310c292863b164e08c2027c00901ee0ad40278071028501e600482b50016042403c80b1008503263c982c90ef502c6000804f01ae1aa41318269014e1044016848102260e0c01e841d046613da03cc001085a131c03c84bb097e0f2c629404f8002179435481510e66029c2c9852508222134134804e814f14ac096409f81621ed2049c0450fc1021e000886904d6010c0054077900202c43db400b81b2000404383710cc6002415a80930b56029c005814516aa1ed403b87f50c46027c05cc2c90f1901de00080cb06760a5c14e80d300ed002e00080870126029c05c84cf003a16ac1b886630132002c06482ab08661ed43f8809f94322a4406f854d15d6027a06fc2f30d36145c10d4093810e00245d58093028a1ed402a82c90ed61e4a049c7f1010e02ec00482b5180a037c015839f0c1a23b45d8816f0126096a06fc001109a037c212829b06a219b206fc001109a037a05dc00111362094426870911da02ea043c7f1000221a409e8009056a039c602839f005609ac476808702de0752073c00110d230140008869029604aa06fc37101be1e2414e40df800e140407380fd01be1b2209ec007036e0dc4004809905961c7c39086fd0f6a2a4450c813d1132181436c409f813e1a2a02aca91143201543bd41478bde24fa0a2c79105921de208cc4870cae19e200bc881002d01f603e8118827f026c2c8401f8a1a007a08cc1190f6504be01987b714aa2012095c00105b2213414d80d30312064c0c3411994aa1faa089c6a90292155c240410f89720002085c8870001041e0008081099625f2066c0450fd502be0228772814321a40004009801200fa04eca2f13010256437800080eb23943454009801201d42d587b50f8a0d540504009801200fa03ecab1060e01f201bc0cd014d002600480370f6a29543fb402187a200ac010809c8073149401480388013000404a803700ea0b3400480af0052009c19d852905ae2c045aa80f98cba01dc07c84250f1103e62188a9e81a7000421282a2815f000403a8037012a0aac292815b0073022c1cf8ca3007214ac59184f6801300042268009055602b61e8809d8002164405785be812b00dc1b880950ee200cc4ee4095800200dc08687b500ea0b3404d82ab011e022c1cf860d04fe2f7c14088a3089e318427b408f8fee185c201880280af00041e8852d098612ec40e827f0812023c00740378f6a01d405680d901f2000406c86a910d20b342f2810900ae16a401b4057800200a4013814f0676041a01bc00101b204242f282cd0d520aac01b844f0462152434d863b0cea16d414f8059155e1f8201bc0010556036408485e510d216ac13f80370fea015c280809c80af005411884510a92105434d84e30a1a086a01bc4330cc617fc01b850101a500de00085e5059a08c4228842308d20d9c26b8037012a015a084c0010bca0b3443485ef015600640848029067620dc41d83c306ce0f942064109800217bc49e82aa81f301d407bc0010d520b342f2898905560f4429b827f09861144007841b0b7e0d9c14c838d0716052463c40ed922a16a206cc371018700cc3f840ad800201d443480c3015a16a2004c001085a053c19d80830216130c58d80088187000403a80c30d52179406680d7055602b429282310a9214ac2ab869b06ce00f431d8263047e08ec12140d780021aa41668029029e14a441d866106cd033600085e5059a262421682ab07a209fc22889030985030e00082cd00ea21a43da80a70172007426780c301922d54065802706762e5c580842500ed032e000808b05550326000800b0191030e06187e08193000415582cd01160e7c13f8bdf089e1e22061c7f10a2e02743fa40b98bde02ac2688019082600042f782cd109a))) (q (q (ReplayFast.packedGroup 6 0x1fca001c0030fed002e163803480070004005800303ad002e00187c5036e00d43f94003980a002404f800100f200ac13580d90162036c07383c508460f3c1d3884917e2010c3b74001807e00040118027102900060148049001203942198001008e185c31787e10a1a005400e868a8003002402480e50016008c0018525022a018c26683cd09160004228858d084213cc02080be80530124087800a804f1d6c08582f0803b026425880f1004a1b443a086e9069601aa005c045004602643f8800b019a1dc43328b4e8017000c0118045004e002402480e5001600cc01483c7079a007426785fd023a024402040338046002462c83530092002c072800102b6009c49d88df05662c14172400b808a008c00480ab01ca01b400581310c2e16fc47583c700660102024c02300d1011605c830700e601140248009017201ec01181070bfa02da024c02310be04ca022c0090172026c040852d0092130c1e8804480e7002405c809b060e01cc040802300da035c610860b0d16140428384c3073e0f14435400184fe0002074c2bd0001039e479800081cb11ac00040df8b62000206dc0ef00010366090800081af170400040d595260002069cb010001032e58d800081930b3c00040c79892000205dc571000102e644d800080e72094000404180e60002003c007008102de2c880008163160400040ad824e0002055c1d10001027e0be8000813b2474000409b95f20002049cafb000102461548000811f21cc000408b91660002043c2cd000102060408000810b0a6c000408385420002035c00700d501f6197800080f70cc40004079864e000203bc299000101d60cc800080e30644000406d832e0002015c2d90001009e1688000804700fc0158023014216a401380230002002433180990126226c1838a970779009e0158023004e018e00080030ac60024235806700bf015c644835906ae1f542bf87f50d36192c123405780120b8c03d4027800200ac00480230142007400182d108d600a4219805700be133c08e8059004e01fc34b88ed00c60bd400d40278fc21fc428b84b10fea189433f802680c70004010807f073e01cc17f84fd0532071202fc00108d6226c29683bc80af000c3e2404b8bba1e2a01cc411016900ae011802b001100be2ee8790805700043b0846a804700fc0118663005600bc023402b8012008c602807f01aa14ac06d40278fea178c43640238006198c04c8027007200ac0118027008b0004040882511361c24183868b0a02301413884c2807300e4011800101020024168874700423012013c0230096198c02b800301322eac022802680af0004004889b060e2be454b81bc809700240248038804f1f0c3c587e70fca0ce41f986330c62009c3894049800202042658111098214c429683c1005a2e240c685eb0dc5008e01f80230096000407480488097012c00180230cc6026402b802b808a00aa02bc00111360c1c345804f8a0e1fc2025c0010046000c08180498cc6011e04c8092804700fc0118009180a00ee000817d00fe104427e805b073e125a010c00100fe0082011c009004600e60078c04806700040c481e6801f002403f8697001e006a015c7570f861f9c3e987e5129e18cc318888b06722cd442980279576117a011c0010102226c2e08af9011214b4261864d078a17aa010c1f50c5223b457c401b801201fc17f835306da1a7c01e854901b5003e0008009060e2be43458125001b14040b8400380020b6c0048327001e0a7402c8809125a006c07a800d0006008a006c0010036002449680f5001e0b6c193829d00b2202400680038416000a00dc00100120c9c007880904160004010801a8047000416d8009064e003c14e840500e6159c01181510a4a02142138583007a0a4c54940238002006e0048327001e202400d40218002003c0048327101224b41b880990cc600341058046801b003c00480ab0002101416d8327053a159c0158073078e10841d38169001a0fa200dc10d00020b6c193836107160c4c0b4400f801e01a2009c00100120c9c025400f8002002449683270fc2198c04c803f008a2fc403f8c04801701d400040098012004c5da800100260084007800b03a20af4091810515fa006c1e9891c80370004443800a801f0004004801300420ad4005819703a2221c15e881f0106006c007828701c9002e00480130042002c09a82c7026d0086000801300160084031819703a2221c02c85bf0752320c04e8961096a12cc2a48501093613d2010c0010026002c11280e90ac21ca401f804900e1004e000803b004200240098057009e0ad40318b55001600cc0118a5500720004155884d004e14a407c8b0080af00243b682c90f09013e0008009056a002c009802100c600ec5aa810d0136008c1b8812f0f6a032c047403b807e018c027803b004201b2027c0010556009c336403b8002018c005810d01360aac01584330fee00ec3da808f14aa237a01dc013001600ec229826f001604340108009056a31641a9838b060e1a2c317812906ba26840f88a190fc900ce3bf82c90f2d00860008009056a262402f82ab0066002c01040338002017c00482b50026013c4c482ab07a2008c1b8814500ae00cc296838080af000402f80090026013c0a282b513120aac01183710066015a02fc0130012013c00580230c3e) (ReplayFast.packedGroup 5 0x8a006c0cb010617ac03a81fa8017001400185cf012a03b417840058182000e01f800b000a000c0008023039200340088115000603a418380ab0002027408584d30152007c34540118006000405081c8801b000401181c90156002402982b500da024c050800d17a631ec30b82c70efd00361cf895b09f9002e002800300160ad400180010012072403688a50125002e00482b5000201e4047808b06c22fc40b4801515a208dc0b640078016001c3f4400b814a1182003c50d156203844da4005800a20cc001801d000e00143e28b1f16321fdc316862f0c8201944304007800a20cc3f08005000600743e28009163200940038acd0fee18bc00b400780ce10b404d800a800b003400380050f8a1fd44558b1f0b422b142f183590d9d00360038011163e00342868ab1136222044da820916322722006c0090932006c183809b001a1a2a008c0050f89001e3f08003000e0014014891500ae2b3400887f48053000c00380050052158c48a805e80531f14012c02b0fe22c645a2813b06720ac2008cb19112d001e3f08003014217fc00286630b56002448a87c5004a2b3401485631362220458c86d30dd600ac3c687d5002202f400380310d3a0dcc3458159011900c60188b190b861a64303899106ee0314288868a80631a6c34f85c306ea181a015c0010ee900a608080510729009603f8013011204041ca86930159001600284a70047002403c80010e8a034a002c00900060dc40478023000a00dc07b80c28047000c00ec009011e0056004802300f20004063808706c22fc40b58ad10565004e01c807d00fe037401c4003800600fa007c0d1014e13e2005c89f0a3a016a001c0031809001600482e3012d000e03485ff0006002c00287e08017002403f800b016a104403e80dc8017003c001c0090016000c0098001002a1f1400c802b0d1608241838321004a007429d81ed0c6d00960008029004a110421e8c8c80570024005800300261f1428880299632031431987f2804b2204389401d898e124406f89851762047c1f540158002013c08d4013811201fc04d830305fe1c2415280848017000c004807902d21c2406340058936143400482e3003a1a2c2578321063e2abc22080250d861d0437a8a95072e0182001cc0500d2004c00185ff036e198c005802b0002002417187c5002a14345578ab1015e2c7c18f84af00ba11044668ae9004a1b0c002866b0b5a1d0437a803108ba00a2015c003001200ec007400b80021dcc3e1800b0fcd00a620c804c8027301400187e106e20074009806880470d8c0f980d4803b126c286800905c61a2c2578209088201ba001c0030c4e)) (q (ReplayFast.packedGroup 3 0x12c22280010a1a00343458321000d003600185cf001202ec3b08147093216e4136809b005a01c408c80cf007a0db417f40018022000c00a800b0b52001400780130012000c02585a9000a1a2c1838147001a000c2e780010012016402984b50e162d5a009c0090006173c05d807f0042004c3b0814709320404056802d04da02cc02a8973080d003e0048003009616a400285010a2e00bc009800f002e020c065870b028e17aa00bc4910002006400185cf0012026c03e8017117601c40a382350af211ba007c0010012014c0078077002d005600a8004802f000c2e7800900fa01ec05140158006173c04a40118016) (ReplayFast.packedGroup 1 0xa000c00480010bae17742ed80f301c6032407540018002001401380028003004400580050b56000c33180150b52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434507 : (runProg 6 (evenMask 217) (s2434507,get4 s2434507 0) p2434507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h43 h44 h54 h58 h59 h61 h64 h91 h122 h123 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u51 := (R (R (R Z4126 u43 43) u107 107) u115 115)
  have u60 := (R (R (R Z4129 u43 43) u107 107) u124 124)
  have u63 := (R (R (R Z4131 u43 43) u107 107) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2434507 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4140,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1063 6),Z1836,(R u54 Z2703 54)⟩,⟨Z463,(R Z1237 u27 27),(R Z2034 u8 8),(R u57 Z2927 57)⟩,⟨(R u70 Z673 70),(R Z1478 u125 125),Z2329,Z3491⟩,⟨Z863,Z1617,Z2471,Z4030⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1120 7),Z1883,(R u54 Z2760 54)⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1320 u89 89) u122 122),(R u57 Z2081 57),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u71 Z723 71),Z1497,Z2348,Z3586⟩,⟨(R Z896 u66 66),(R u1 Z1656 1),(R u57 (R u51 Z2499 51) 57),Z4052⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z1156 71),(R u54 (R u6 Z1924 6) 54),(R u63 (R u51 Z2811 51) 63)⟩,⟨Z596,(R u60 Z1391 60),(R (R Z2167 u105 105) u122 122),Z3325⟩,⟨Z768,Z1523,Z2372,Z3670⟩,⟨(R Z976 u148 148),Z1721,(R (R Z2593 u118 118) u122 122),Z4090⟩⟩,⟨⟨Z431,Z1196,(R u7 Z1978 7),(R (R Z2858 u115 115) u127 127)⟩,⟨Z633,(R Z1427 u124 124),Z2289,Z3388⟩,⟨(R u1 Z800 1),(R u91 Z1561 91),(R (R Z2434 u107 107) u127 127),Z3823⟩,⟨(R Z1025 u5 5),(R u51 Z1752 51),(R u60 Z2658 60),(R (R Z4113 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u54 (R u6 Z1077 6) 54),Z1842,(R (R Z2726 u61 61) u181 181)⟩,⟨(R Z472 u66 66),Z1281,Z2045,(R u54 Z3178 54)⟩,⟨(R u70 Z679 70),Z1482,Z2333,Z3505⟩,⟨Z873,Z1634,Z2479,Z4036⟩⟩,⟨⟨(R u70 Z278 70),(R u7 Z1127 7),Z1890,(R u54 Z2765 54)⟩,⟨Z562,(R u123 (R u91 Z1358 91) 123),Z2124,Z3310⟩,⟨(R u71 Z730 71),Z1509,Z2358,Z3611⟩,⟨(R u51 Z911 51),Z1693,(R u57 Z2506 57),Z4058⟩⟩,⟨⟨(R u1 Z379 1),Z1170,(R u70 Z1940 70),(R u63 (R u51 Z2817 51) 63)⟩,⟨Z607,(R u60 Z1395 60),Z2262,Z3352⟩,⟨Z775,Z1529,Z2382,Z3746⟩,⟨Z981,Z1727,(R (R (R u51 Z2618 51) u59 59) u179 179),Z4094⟩⟩,⟨⟨Z440,Z1204,(R u71 Z1999 71),Z2890⟩,⟨(R u6 Z642 6),Z1439,(R (R Z2301 u61 61) u173 173),Z3415⟩,⟨(R u1 Z811 1),(R u91 Z1566 91),Z2444,Z4015⟩,⟨Z1035,(R (R (R Z1797 u67 67) u107 107) u115 115),(R u60 Z2665 60),Z4118⟩⟩⟩,⟨⟨⟨⟨Z161,Z4160,Z161,Z161⟩,(R u70 Z1095 70),Z1850,(R (R Z2750 u118 118) u125 125)⟩,⟨(R u91 Z503 91),(R (R Z1293 u58 58) u154 154),Z2054,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨(R u7 Z694 7),Z1487,Z2337,Z3522⟩,⟨Z880,Z1638,Z2484,Z4040⟩⟩,⟨⟨(R u7 Z296 7),(R u71 Z1142 71),(R Z1901 u69 69),(R u54 Z2770 54)⟩,⟨Z569,(R u123 (R u91 Z1368 91) 123),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3315 u124 124) u127 127)⟩,⟨Z745,Z1513,Z2362,Z3635⟩,⟨(R u91 Z929 91),Z1701,(R u54 Z2560 54),Z4078⟩⟩,⟨⟨(R u65 Z396 65),Z1178,(R Z1952 u118 118),(R u63 Z2821 63)⟩,⟨Z613,(R u91 Z1404 91),(R (R Z2272 u107 107) u124 124),Z3375⟩,⟨Z784,Z1533,(R u63 Z2396 63),Z3754⟩,⟨Z995,Z1736,(R u51 Z2648 51),Z4100⟩⟩,⟨⟨Z448,(R Z1213 u72 72),(R u71 Z2004 71),Z2902⟩,⟨(R u6 Z650 6),(R (R Z1453 u61 61) u157 157),Z2311,Z3443⟩,⟨(R (R Z840 u89 89) u113 113),Z1587,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4020⟩,⟨Z1043,Z1806,Z2686,(R (R Z4124 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1110,(R Z1875 u5 5),(R u54 Z2756 54)⟩,⟨Z527,Z1312,(R Z2063 u72 72),(R u63 Z3231 63)⟩,⟨(R u7 Z706 7),Z1492,Z2342,Z3550⟩,⟨Z889,(R u1 Z1649 1),(R u57 (R u51 Z2490 51) 57),Z4046⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1150 71),(R u6 Z1918 6),(R u54 Z2778 54)⟩,⟨Z578,Z1387,Z2161,Z3320⟩,⟨Z755,Z1518,Z2367,Z3645⟩,⟨Z958,(R Z1715 u2 2),(R (R (R Z2589 u113 113) u118 118) u122 122),Z4083⟩⟩,⟨⟨Z421,(R Z1187 u8 8),(R u7 Z1973 7),Z2836⟩,⟨Z622,Z1412,Z2280,Z3382⟩,⟨(R Z791 u72 72),(R u63 Z1544 63),Z2412,Z3811⟩,⟨Z1002,(R Z1744 u66 66),(R u51 Z2653 51),Z4106⟩⟩,⟨⟨Z454,(R u57 Z1225 57),Z2022,(R Z2908 u118 118)⟩,⟨(R u70 Z664 70),Z1462,(R (R Z2325 u105 105) u125 125),Z3470⟩,⟨Z854,(R (R Z1609 u64 64) u160 160),Z2467,Z4024⟩,⟨(R Z1053 u69 69),(R (R Z1825 u44 44) u164 164),(R (R Z2695 u115 115) u124 124),(R (R Z4130 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4142,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u54 (R u6 Z1067 6) 54),Z1837,(R u54 Z2704 54)⟩,⟨Z466,Z1269,(R Z2035 u8 8),(R u57 Z2928 57)⟩,⟨(R u70 Z674 70),(R (R Z1479 u89 89) u125 125),Z2330,Z3495⟩,⟨(R Z866 u2 2),Z1627,Z2475,Z4032⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1122 7),Z1884,(R u54 Z2761 54)⟩,⟨Z554,(R Z1321 u122 122),(R u57 Z2083 57),Z3304⟩,⟨(R u71 Z726 71),Z1500,Z2351,Z3602⟩,⟨Z898,(R u65 Z1670 65),(R u57 (R u51 Z2502 51) 57),(R (R Z4053 u43 43) u107 107)⟩⟩,⟨⟨(R u1 Z373 1),Z1158,(R u54 (R u6 Z1925 6) 54),(R u51 Z2813 51)⟩,⟨Z599,Z1392,(R (R Z2168 u105 105) u122 122),Z3327⟩,⟨Z769,Z1525,Z2374,Z3689⟩,⟨(R Z977 u148 148),Z1722,(R u51 Z2613 51),Z4091⟩⟩,⟨⟨Z433,Z1198,(R u71 Z1988 71),Z2859⟩,⟨(R u6 Z635 6),Z1428,(R (R Z2297 u61 61) u173 173),Z3390⟩,⟨(R u1 Z802 1),Z1562,Z2435,Z3854⟩,⟨(R Z1027 u5 5),(R (R Z1768 u3 3) u43 43),(R u60 Z2661 60),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4149,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1086 70),Z1847,Z2742⟩,⟨Z474,Z1286,Z2048,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z682,Z1484,Z2334,Z3517⟩,⟨Z875,Z1635,Z2480,Z4037⟩⟩,⟨⟨(R u70 Z279 70),(R u7 Z1129 7),Z1892,(R u54 Z2766 54)⟩,⟨Z565,(R u91 Z1365 91),Z2126,(R (R Z3311 u124 124) u127 127)⟩,⟨(R u71 Z732 71),Z1510,Z2359,Z3613⟩,⟨(R (R Z919 u3 3) u27 27),Z1695,Z2541,Z4059⟩⟩,⟨⟨(R u1 Z382 1),Z1172,(R u70 Z1944 70),(R u51 Z2818 51)⟩,⟨Z609,(R Z1396 u27 27),Z2264,Z3353⟩,⟨Z777,Z1530,(R u63 Z2385 63),Z3749⟩,⟨Z984,Z1730,(R (R (R u51 Z2619 51) u59 59) u179 179),Z4095⟩⟩,⟨⟨(R Z442 u2 2),Z1207,(R u71 Z2000 71),Z2891⟩,⟨(R u6 Z644 6),(R (R Z1450 u61 61) u157 157),(R (R Z2302 u61 61) u173 173),Z3417⟩,⟨(R u65 Z821 65),(R u91 Z1571 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4016⟩,⟨Z1037,(R (R (R Z1798 u67 67) u107 107) u115 115),Z2666,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4163,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1097 70),Z1851,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨(R u91 Z506 91),(R (R Z1294 u58 58) u154 154),(R Z2059 u72 72),(R (R Z3208 u118 118) u125 125)⟩,⟨(R u7 Z695 7),Z1488,Z2339,Z3524⟩,⟨Z882,Z1639,Z2485,Z4041⟩⟩,⟨⟨(R u7 Z297 7),(R u71 Z1144 71),Z1905,(R u54 Z2771 54)⟩,⟨Z574,(R u91 (R Z1369 u89 89) 91),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3317⟩,⟨Z749,Z1514,Z2363,Z3641⟩,⟨(R u91 Z935 91),Z1704,(R (R Z2565 u58 58) u178 178),Z4079⟩⟩,⟨⟨(R u65 Z399 65),Z1181,Z1958,(R u63 (R u51 Z2823 51) 63)⟩,⟨Z616,(R u91 Z1406 91),(R (R Z2273 u107 107) u124 124),Z3376⟩,⟨(R Z786 u72 72),Z1534,(R u63 Z2398 63),Z3756⟩,⟨Z998,(R Z1741 u66 66),(R u60 (R u51 Z2649 51) 60),Z4102⟩⟩,⟨⟨Z450,(R Z1214 u72 72),Z2005,Z2903⟩,⟨(R u6 Z651 6),(R (R Z1454 u61 61) u157 157),Z2317,Z3445⟩,⟨Z845,Z1590,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4021⟩,⟨Z1045,(R (R Z1820 u44 44) u164 164),Z2689,(R (R Z4125 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u7 Z1113 7),Z1879,(R u54 Z2757 54)⟩,⟨Z538,(R (R Z1317 u89 89) u122 122),(R u57 Z2070 57),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z714 71),Z1493,Z2343,Z3553⟩,⟨(R Z892 u66 66),(R u1 Z1650 1),(R u57 Z2493 57),Z4049⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1152 71),(R u6 Z1920 6),Z2806⟩,⟨Z579,(R u60 Z1388 60),(R (R Z2164 u105 105) u122 122),Z3321⟩,⟨Z758,Z1519,Z2368,Z3651⟩,⟨(R Z972 u148 148),(R Z1716 u2 2),(R (R Z2590 u113 113) u118 118),Z4085⟩⟩,⟨⟨Z424,Z1190,(R u7 Z1974 7),(R (R Z2853 u115 115) u127 127)⟩,⟨Z625,Z1413,Z2281,Z3384⟩,⟨Z792,(R u63 Z1549 63),(R (R Z2429 u107 107) u127 127),Z3813⟩,⟨Z1003,(R Z1745 u66 66),(R u60 (R u51 Z2655 51) 60),Z4108⟩⟩,⟨⟨Z457,(R u57 Z1226 57),Z2025,(R Z2909 u118 118)⟩,⟨(R u70 Z667 70),Z1468,(R Z2326 u125 125),Z3472⟩,⟨Z856,(R (R Z1610 u64 64) u160 160),Z2468,Z4025⟩,⟨(R Z1054 u69 69),Z1827,(R (R Z2697 u115 115) u124 124),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4143,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u54 (R u6 Z1073 6) 54),Z1839,(R u54 Z2706 54)⟩,⟨(R Z468 u66 66),Z1275,Z2038,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u70 Z676 70),(R (R Z1480 u89 89) u125 125),Z2331,Z3500⟩,⟨(R Z868 u2 2),Z1628,Z2476,Z4034⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u7 Z1124 7),Z1886,(R u54 Z2762 54)⟩,⟨Z557,(R u123 (R u91 Z1355 91) 123),(R Z2086 u43 43),Z3305⟩,⟨(R u71 Z727 71),Z1502,Z2356,Z3608⟩,⟨(R u51 Z902 51),(R u65 Z1673 65),(R u57 (R u51 Z2503 51) 57),Z4055⟩⟩,⟨⟨(R u1 Z376 1),Z1163,(R u70 Z1935 70),(R u63 Z2814 63)⟩,⟨(R Z601 u5 5),(R u60 Z1393 60),(R Z2169 u122 122),Z3328⟩,⟨Z771,Z1526,Z2377,Z3696⟩,⟨Z978,Z1724,(R (R (R u51 Z2615 51) u59 59) u179 179),(R (R Z4092 u43 43) u107 107)⟩⟩,⟨⟨Z434,Z1200,(R u71 Z1993 71),(R u54 Z2862 54)⟩,⟨(R u6 Z638 6),Z1429,(R (R Z2299 u61 61) u173 173),Z3412⟩,⟨(R u1 Z804 1),Z1563,Z2437,Z3866⟩,⟨Z1032,Z1773,(R u60 Z2662 60),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4151,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1089 70),Z1848,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨(R (R (R Z500 u3 3) u27 27) u43 43),(R (R Z1291 u58 58) u154 154),Z2049,Z3200⟩,⟨Z686,Z1485,Z2335,Z3519⟩,⟨Z876,Z1636,Z2482,(R (R Z4038 u43 43) u107 107)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u7 Z1130 7),Z1895,(R u54 Z2767 54)⟩,⟨Z566,(R u123 (R u91 Z1366 91) 123),Z2135,(R (R Z3312 u124 124) u127 127)⟩,⟨Z735,Z1511,Z2360,Z3632⟩,⟨Z925,Z1696,(R u54 Z2547 54),Z4061⟩⟩,⟨⟨(R u1 Z385 1),Z1174,(R u70 Z1946 70),(R u51 Z2819 51)⟩,⟨Z610,(R u91 Z1402 91),Z2267,Z3372⟩,⟨Z778,Z1531,(R u63 Z2390 63),Z3750⟩,⟨Z990,Z1731,(R (R (R u51 Z2620 51) u59 59) u179 179),Z4097⟩⟩,⟨⟨(R Z443 u2 2),(R Z1210 u72 72),(R u71 Z2002 71),Z2892⟩,⟨(R u6 Z647 6),(R (R Z1451 u61 61) u157 157),Z2304,Z3427⟩,⟨(R u65 Z824 65),(R u91 Z1572 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4018⟩,⟨Z1039,Z1799,(R u60 Z2667 60),Z4121⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u70 Z1100 70),Z1852,(R u54 Z2754 54)⟩,⟨(R u91 Z512 91),(R (R Z1295 u58 58) u154 154),(R Z2060 u72 72),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨(R u7 Z700 7),Z1490,Z2340,Z3545⟩,⟨Z884,(R u1 Z1644 1),Z2486,Z4043⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u71 Z1146 71),(R u6 Z1912 6),(R u54 Z2776 54)⟩,⟨Z575,Z1375,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3318⟩,⟨Z751,Z1516,Z2365,Z3642⟩,⟨(R (R Z947 u67 67) u115 115),Z1707,Z2583,(R (R Z4080 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z405 65),(R Z1184 u8 8),(R u7 Z1967 7),(R u63 (R u51 Z2824 51) 63)⟩,⟨Z618,(R u91 Z1407 91),(R (R Z2274 u107 107) u124 124),Z3378⟩,⟨(R Z787 u72 72),(R u63 Z1538 63),(R Z2404 u43 43),Z3757⟩,⟨Z999,(R Z1742 u66 66),(R u51 Z2651 51),(R (R Z4103 u43 43) u107 107)⟩⟩,⟨⟨Z451,(R Z1215 u72 72),Z2016,(R Z2906 u118 118)⟩,⟨(R u6 Z653 6),Z1456,(R (R Z2323 u105 105) u125 125),Z3446⟩,⟨Z847,Z1595,Z2464,(R (R Z4022 u43 43) u107 107)⟩,⟨Z1048,(R (R Z1823 u44 44) u164 164),Z2692,(R (R Z4127 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u7 Z1116 7),Z1880,(R u54 Z2758 54)⟩,⟨(R (R Z550 u44 44) u140 140),(R (R Z1318 u89 89) u122 122),(R u57 Z2072 57),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z717 71),Z1494,Z2345,Z3555⟩,⟨(R Z894 u66 66),(R u1 Z1653 1),(R u57 Z2496 57),Z4050⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1153 71),(R u54 (R u6 Z1921 6) 54),(R u51 Z2807 51)⟩,⟨Z580,Z1389,(R Z2165 u105 105),Z3322⟩,⟨(R Z760 u8 8),Z1520,Z2369,Z3661⟩,⟨(R Z973 u148 148),(R Z1718 u2 2),(R (R Z2591 u113 113) u122 122),Z4086⟩⟩,⟨⟨Z425,Z1191,(R u7 Z1976 7),(R (R Z2854 u115 115) u127 127)⟩,⟨(R Z627 u69 69),Z1415,Z2283,Z3385⟩,⟨(R u1 Z795 1),(R u63 Z1550 63),(R (R Z2431 u107 107) u127 127),Z3816⟩,⟨Z1004,Z1746,(R u60 (R u51 Z2656 51) 60),Z4109⟩⟩,⟨⟨Z459,(R u57 Z1234 57),Z2028,(R Z2911 u118 118)⟩,⟨(R u70 Z668 70),(R (R Z1476 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),Z3473⟩,⟨Z858,(R (R Z1612 u64 64) u160 160),Z2469,Z4027⟩,⟨(R Z1056 u69 69),Z1828,(R (R Z2698 u115 115) u124 124),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4145,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u54 (R u6 Z1076 6) 54),Z1841,(R u54 Z2707 54)⟩,⟨(R Z469 u66 66),Z1277,Z2043,Z3158⟩,⟨(R u70 Z677 70),Z1481,Z2332,Z3501⟩,⟨Z872,Z1629,Z2478,Z4035⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1126 7),Z1889,(R u54 Z2764 54)⟩,⟨Z560,(R u123 (R u91 Z1357 91) 123),Z2117,Z3306⟩,⟨(R u71 Z729 71),Z1508,Z2357,Z3610⟩,⟨(R u51 Z905 51),(R (R Z1687 u105 105) u113 113),(R u57 Z2505 57),Z4056⟩⟩,⟨⟨(R u1 Z377 1),Z1168,(R u70 Z1938 70),(R u63 Z2815 63)⟩,⟨(R Z602 u5 5),(R u60 Z1394 60),Z2260,Z3351⟩,⟨Z772,Z1528,Z2381,Z3703⟩,⟨Z980,Z1725,(R (R (R u51 Z2616 51) u59 59) u179 179),Z4093⟩⟩,⟨⟨Z437,Z1202,(R u71 Z1994 71),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u6 Z641 6),Z1430,(R (R Z2300 u61 61) u173 173),Z3413⟩,⟨(R u1 Z806 1),(R u91 Z1565 91),Z2439,Z3868⟩,⟨Z1034,(R (R (R Z1796 u67 67) u107 107) u115 115),(R u60 Z2664 60),Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4158,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1091 70),Z1849,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨Z501,(R (R Z1292 u58 58) u154 154),Z2051,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨(R u7 Z688 7),Z1486,Z2336,Z3521⟩,⟨Z878,Z1637,Z2483,Z4039⟩⟩,⟨⟨(R u7 Z295 7),(R u71 Z1139 71),(R Z1900 u69 69),(R u54 Z2768 54)⟩,⟨Z568,(R u123 (R u91 Z1367 91) 123),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3313 u124 124) u127 127)⟩,⟨Z739,Z1512,Z2361,Z3633⟩,⟨(R u91 Z926 91),Z1698,(R u54 Z2548 54),Z4077⟩⟩,⟨⟨(R u1 Z386 1),Z1176,(R u70 Z1949 70),(R u63 Z2820 63)⟩,⟨Z612,(R u91 Z1403 91),(R (R Z2270 u107 107) u124 124),Z3373⟩,⟨Z781,Z1532,(R u63 Z2392 63),Z3752⟩,⟨Z992,Z1733,Z2647,Z4098⟩⟩,⟨⟨(R Z446 u2 2),(R Z1212 u72 72),(R u71 Z2003 71),Z2895⟩,⟨(R u6 Z648 6),(R (R Z1452 u61 61) u157 157),Z2306,Z3441⟩,⟨(R u65 Z830 65),(R Z1584 u127 127),(R (R Z2459 u64 64) u176 176),Z4019⟩,⟨Z1041,Z1800,Z2685,(R (R Z4123 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z187,(R Z1105 u118 118),(R Z1874 u5 5),(R u54 Z2755 54)⟩,⟨(R (R Z522 u67 67) u107 107),Z1307,(R Z2061 u72 72),(R (R Z3210 u118 118) u122 122)⟩,⟨(R u7 Z701 7),Z1491,Z2341,Z3546⟩,⟨Z886,(R u1 Z1647 1),Z2487,Z4044⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1148 71),(R u54 (R u6 Z1915 6) 54),(R u54 Z2777 54)⟩,⟨Z577,Z1386,Z2158,Z3319⟩,⟨Z752,Z1517,Z2366,Z3644⟩,⟨Z951,Z1710,(R (R (R Z2588 u113 113) u118 118) u122 122),Z4082⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1186 u8 8),(R u7 Z1968 7),Z2835⟩,⟨Z619,(R u91 Z1409 91),Z2276,Z3380⟩,⟨(R Z789 u72 72),(R u63 Z1543 63),Z2410,Z3810⟩,⟨Z1001,(R Z1743 u66 66),(R u60 (R u51 Z2652 51) 60),Z4105⟩⟩,⟨⟨Z453,(R u57 Z1223 57),Z2019,(R Z2907 u118 118)⟩,⟨(R u70 Z661 70),Z1457,(R Z2324 u105 105),Z3469⟩,⟨Z849,Z1601,Z2466,Z4023⟩,⟨(R Z1051 u69 69),(R (R Z1824 u44 44) u164 164),(R (R Z2694 u115 115) u124 124),(R (R Z4128 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u7 Z1118 7),Z1881,(R u54 Z2759 54)⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1319 u89 89) u122 122),(R u57 Z2074 57),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z721 71),Z1496,Z2346,Z3581⟩,⟨(R Z895 u66 66),(R u1 Z1655 1),(R u57 Z2497 57),Z4051⟩⟩,⟨⟨Z368,(R u71 Z1155 71),(R u6 Z1923 6),(R u63 Z2808 63)⟩,⟨Z590,(R u60 Z1390 60),(R (R Z2166 u105 105) u122 122),Z3323⟩,⟨(R Z761 u8 8),Z1522,Z2371,Z3663⟩,⟨(R Z975 u148 148),Z1720,(R (R (R Z2592 u113 113) u118 118) u122 122),Z4088⟩⟩,⟨⟨Z428,Z1194,(R u7 Z1977 7),(R (R Z2857 u115 115) u127 127)⟩,⟨(R Z630 u69 69),Z1418,Z2287,Z3386⟩,⟨(R u1 Z798 1),(R Z1555 u27 27),(R (R Z2433 u107 107) u127 127),Z3817⟩,⟨Z1022,(R u51 Z1749 51),(R u51 Z2657 51),Z4111⟩⟩,⟨⟨Z460,(R u57 Z1235 57),(R Z2033 u8 8),(R u57 Z2926 57)⟩,⟨(R u70 Z670 70),(R (R Z1477 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3488⟩,⟨Z860,(R (R Z1613 u64 64) u160 160),Z2470,Z4028⟩,⟨Z1057,Z1833,Z2700,Z4138⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434507 ok2434507)
