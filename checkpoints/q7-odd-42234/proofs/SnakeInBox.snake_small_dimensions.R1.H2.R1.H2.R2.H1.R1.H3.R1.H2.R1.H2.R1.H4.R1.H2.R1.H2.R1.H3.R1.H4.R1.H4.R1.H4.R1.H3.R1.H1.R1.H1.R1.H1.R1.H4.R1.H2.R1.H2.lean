import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2456250 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 127004935774371) (lf 196625) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405487) (lf 105181121531399715324264476)) (node (node (lf 9961593105864873607174) (lf 3522857) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 499757) (lf 109963242962996) (lf 499757) (lf 499757)) (lf 55531042054213) (lf 6913040483)) (node (node (lf 84626873552489231146975240) (lf 3490133) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103366442524836) (lf 136354072559706) (lf 103366442524836) (lf 103366442524836)) (lf 120410416439491) (lf 136904835899593)) (node (node (lf 53330676293661) (lf 3473789) (lf 53330676293661) (lf 53330676293661)) (lf 34638576050203) (lf 5704933445) (lf 140753059315888))) (node (node (node (lf 1597603) (lf 3195149) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 14630469649) (lf 57727649128485) (lf 57727649128485)) (lf 9371810785588751483038) (lf 8265136760400524181660)) (node (node (lf 1319057) (lf 3506485) (lf 1319057) (lf 1319057)) (node (lf 4228243495) (lf 125356540198966) (lf 4228243495) (lf 4228243495)) (lf 8412670170696942895236) (lf 128108474179749)) (node (node (lf 1286173) (lf 3408225) (lf 1286173) (lf 1286173)) (node (lf 101167352037526) (lf 138553901154406) (lf 101167352037526) (lf 101167352037526)) (lf 13758980293) (lf 13355938164155175485482)) (node (node (lf 3422871587) (lf 12080021509) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 1818822) (lf 2072811))) (node (node (node (lf 1368199) (lf 3277077) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 11274616856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744825) (lf 123710025195679)) (node (node (lf 1220629) (lf 3309887) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 139650460008506) (lf 35737416605737) (lf 35737416605737)) (lf 15503777987) (lf 131407277777095)) (node (node (lf 12684894365) (lf 3391851) (lf 12684894365) (lf 12684894365)) (lf 66524816023605) (lf 100949364644900102929465414) (lf 69826438324303)) (node (node (lf 55528894341157) (lf 15436128358) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 1794139) (lf 140754468700348))) (node (node (node (lf 1286289) (lf 3391779) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 100066832859176) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 6510321697)) (node (node (lf 1237015) (lf 3227975) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 128656283091016) (lf 3557187603) (lf 3557187603)) (lf 1044949476249747592) (lf 66527500738601)) (node (node (lf 10805829783) (lf 3506547) (lf 10805829783) (lf 10805829783)) (lf 106115288703145) (lf 14027448525) (lf 140203773452463)) (node (node (lf 8412526037914533249156) (lf 12885426183) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244511) (lf 1810525) (lf 141304358969537)))) (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 12080021521) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372703) (lf 123709890977949)) (node (node (lf 1302663) (lf 3260715) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 125356405981236) (lf 11879686309) (lf 11879686309)) (lf 112713432342723) (lf 7181492323)) (node (node (lf 50031738740763) (lf 3342681) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 126458870415456) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053962173398221003) (lf 16712016041)) (node (node (lf 123705863954589) (lf 3383707) (lf 123705863954589) (lf 123705863954589)) (lf 11584834534455803985946) (lf 6241820741) (lf 203416228479026))) (node (node (node (lf 303109) (lf 3326221) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582280) (lf 15301640209) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738221944865) (lf 9298167940976408625308)) (node (node (lf 1812111379) (lf 3424567) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 138550679928886) (lf 11879702695) (lf 11879702695)) (lf 43435608825923) (lf 15369535652)) (node (node (lf 6241361947) (lf 3260771) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558581) (lf 139653681234026) (lf 35737953558581) (lf 35737953558581)) (lf 14832738501) (lf 7181475885)) (node (node (lf 11208532131) (lf 12885426181) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 14899789974) (lf 2089179))) (node (node (node (lf 79791760533807327459983364) (lf 3490073) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 12885426200) (lf 1400875) (lf 1400875)) (lf 106115557171361) (lf 140202833862863)) (node (node (lf 46731190542357) (lf 3440961) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 123158187999296) (lf 11879702701) (lf 11879702701)) (lf 4899528773) (lf 130857454854310)) (node (node (lf 14832607389) (lf 3195245) (lf 14832607389) (lf 14832607389)) (lf 35737953443865) (lf 16040730831) (lf 13503516619794991923246)) (node (node (lf 95119098552483) (lf 16644087928) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472877) (lf 51133398212635) (lf 210015244501054))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (node (lf 1053944578930204834) (lf 116559507521576) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570617411) (lf 123710025212065)) (node (node (lf 100615985488019) (lf 3195211) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840803) (lf 119860995244116) (lf 3959840803) (lf 3959840803)) (lf 58829979623499) (lf 136904835916005)) (node (node (lf 12819095707) (lf 3408249) (lf 12819095707) (lf 12819095707)) (lf 864792845495992488) (lf 14027432137) (lf 16040927409)) (node (node (lf 30239321546787) (lf 14228185172) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956087) (lf 53332555816989) (lf 17249050873)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 12482723857) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015911309487) (lf 123709890928845)) (node (node (lf 1695919) (lf 3244337) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (lf 125907840311491) (lf 7181459491)) (node (node (lf 87421711769747) (lf 3490139) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437233557518980268054) (lf 139653010145376) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5436448843) (lf 1925227)) (node (node (lf 1008894837821505680) (lf 3506559) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1548349) (lf 12544200348022960848916) (lf 141303956185273))) (node (node (node (lf 1351813) (lf 3260687) (lf 1351813) (lf 1351813)) (node (lf 101716705222823) (lf 15704342545) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238511067168) (lf 53332690034719)) (node (node (lf 5570224147) (lf 3359035) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (lf 12027628456416746422278) (lf 57731273482279)) (node (node (lf 4093878293) (lf 3424613) (lf 4093878293) (lf 4093878293)) (lf 35737953558569) (lf 6376005711) (lf 8389435437)) (node (node (lf 1351717) (lf 14228168788) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 8120868937) (lf 1794235))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (node (lf 10994520702001000833058) (lf 15033171992) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115288670369) (lf 14967070879)) (node (node (lf 83418980840616371656237060) (lf 3490115) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751766697) (lf 136352327729216) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 1908841)) (node (node (lf 4228128799) (lf 3285391) (lf 4228128799) (lf 4228128799)) (lf 94300641436780481776779288) (lf 14966972615) (lf 16040943791)) (node (node (lf 125905692565667) (lf 1187975) (lf 125905692565667) (lf 125905692565667)) (lf 7084401006900703232156) (lf 12765570287955625001034) (lf 141304358887647))) (node (node (node (lf 385041) (lf 3211559) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 126455112319016) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 141302345474257)) (node (node (lf 819742003734659206) (lf 3178833) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11363464596172608782372) (lf 128657088397396) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979607107) (lf 15638257865)) (node (node (lf 14966841503) (lf 3506553) (lf 14966841503) (lf 14966841503)) (lf 1116998273120764072) (lf 6107603027) (lf 17248886993)) (node (node (lf 56628540153895) (lf 15301640199) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148511) (lf 68725718605901) (lf 17249050817)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 13422362641) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 139103322218653)) (node (node (lf 270353) (lf 3375413) (lf 270353) (lf 270353)) (node (lf 7449485359) (lf 109963377180726) (lf 7449485359) (lf 7449485359)) (lf 125908377215173) (lf 6778806341)) (node (node (lf 120407194820755) (lf 3342685) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107859607) (lf 138553766936676) (lf 101717107859607) (lf 101717107859607)) (lf 663629) (lf 7181459531)) (node (node (lf 2617548835) (lf 1187973) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 14295793812) (lf 16712007864))) (node (node (node (lf 319495) (lf 3522835) (lf 319495) (lf 319495)) (node (lf 128105521160357) (lf 16912449553) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421857) (lf 69825364451359)) (node (node (lf 10134659219) (lf 3506491) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (lf 13893181639) (lf 13208364209916567371814)) (node (node (lf 10805813403) (lf 3408231) (lf 10805813403) (lf 10805813403)) (lf 66524279136297) (lf 7449731147) (lf 1957999)) (node (node (lf 55528894275619) (lf 15033475168) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187741) (lf 6510157849) (lf 208915598639164))) (node (node (node (lf 368669) (lf 3211553) (lf 368669) (lf 368669)) (node (lf 102816082665643) (lf 16643981336) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595480224) (lf 1843297)) (node (node (lf 117110136348821) (lf 3293509) (lf 117110136348821) (lf 117110136348821)) (node (lf 7084346957107568115856) (lf 119860189937736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044949476249747652) (lf 66527500755017)) (node (node (lf 6375596059) (lf 3359091) (lf 6375596059) (lf 6375596059)) (lf 136901614297269) (lf 1712209) (lf 17114718415)) (node (node (lf 125906229469349) (lf 12080021511) (lf 125906229469349) (lf 125906229469349)) (lf 9298010295745849426076) (lf 12765570287405265141786) (lf 1153061708313116862))) (node (node (node (lf 647175) (lf 3408169) (lf 647175) (lf 647175)) (node (lf 4094042157) (lf 139649252048936) (lf 4094042157) (lf 4094042157)) (lf 1613893) (lf 1153045214564941984)) (node (node (lf 3825410071) (lf 3277139) (lf 3825410071) (lf 3825410071)) (node (lf 11363464596172608667668) (lf 123159932829786) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416455883) (lf 128108608430249)) (node (node (lf 53328528793625) (lf 3375485) (lf 53328528793625) (lf 53328528793625)) (lf 33539064487963) (lf 6107586579) (lf 140753462165680)) (node (node (lf 88859811084653856798556166) (lf 16643981319) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672815) (lf 68725987057693) (lf 141303956119745))))) (node (node (node (node (node (lf 155655) (lf 3195139) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 1187864) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405471) (lf 123709890978005)) (node (node (lf 1302673) (lf 3162411) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 116560312827956) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 7181475939)) (node (node (lf 1269787) (lf 3178841) (lf 1269787) (lf 1269787)) (node (lf 103366442524820) (lf 138553095848026) (lf 103366442524820) (lf 103366442524820)) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 53330676293657) (lf 3506557) (lf 53330676293657) (lf 53330676293657)) (lf 32439015923739) (lf 5704933397) (lf 811091))) (node (node (node (lf 873787397950718084) (lf 3244301) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89462576903014139050622984) (lf 14630920282) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588483047582) (lf 9298167940976811344028)) (node (node (lf 1450129) (lf 3522869) (lf 1450129) (lf 1450129)) (node (lf 7449468967) (lf 126456051843126) (lf 7449468967) (lf 7449468967)) (lf 8412670172895966150788) (lf 15571132612)) (node (node (lf 2214830107) (lf 3440993) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552431766) (lf 139653412798566) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738507) (lf 130857655943338)) (node (node (lf 6644097059) (lf 12214255621) (lf 6644097059) (lf 6644097059)) (lf 35738221977645) (lf 1818774) (lf 2072795))) (node (node (node (lf 1630343) (lf 3293461) (lf 1630343) (lf 1630343)) (node (lf 8560118005452542083208) (lf 12080021528) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691323553) (lf 15101321423)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 11215841098488869093392) (lf 109964048269376) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15503843527) (lf 131407277777063)) (node (node (lf 14832378013) (lf 3441003) (lf 14832378013) (lf 14832378013)) (lf 31339638497305) (lf 14027448523) (lf 69826438324271)) (node (node (lf 88253503491431971867082756) (lf 15704342533) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557138605) (lf 52233044189267) (lf 2089087))) (node (node (node (lf 1417361) (lf 3424547) (lf 1417361) (lf 1417361)) (node (lf 129204361715875) (lf 102265856147496) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 12986944728738600452128)) (node (node (lf 30238247673875) (lf 3342663) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959873587) (lf 136352864600136) (lf 3959873587) (lf 3959873587)) (lf 1044949476249731208) (lf 57731139051561)) (node (node (lf 12819112095) (lf 3539315) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 14027448521) (lf 9372022478413690945710)) (node (node (lf 8412526040113556504708) (lf 13422362631) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956091) (lf 53332555817045) (lf 17249067233)))) (node (node (node (node (lf 548883) (lf 3293443) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 12080783412) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117047) (lf 121510733455565)) (node (node (lf 1433735) (lf 3309867) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 126455917625396) (lf 12685025453) (lf 12685025453)) (lf 117111478853827) (lf 6913024067)) (node (node (lf 50031738707987) (lf 3359067) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 128657893703776) (lf 1499191) (lf 1499191)) (lf 1053962173263995074) (lf 15638012073)) (node (node (lf 123708011454623) (lf 3408255) (lf 123708011454623) (lf 123708011454623)) (lf 11584825526706189451290) (lf 6241820693) (lf 2039929))) (node (node (node (lf 565253) (lf 3162383) (lf 565253) (lf 565253)) (node (lf 89464347826477860678565896) (lf 15302008932) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238779568176) (lf 1826911)) (node (node (lf 3422724115) (lf 3473719) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 139650191573046) (lf 12819243183) (lf 12819243183)) (lf 56629748359235) (lf 127558718357668)) (node (node (lf 2214830101) (lf 3309923) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813353) (lf 138555109113976) (lf 31339772813353) (lf 31339772813353)) (lf 990906280989769924) (lf 8389484621)) (node (node (lf 11476967587) (lf 13422362629) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 6510256201) (lf 2089147))) (node (node (node (lf 756683911430455428) (lf 3162395) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827831877675) (lf 13422362648) (lf 58827831877675) (lf 58827831877675)) (lf 106115557105825) (lf 140202833862815)) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 125357211287616) (lf 106114751783081) (lf 106114751783081)) (lf 40136939708425) (lf 127558852591782)) (node (node (lf 8117414157133615939732) (lf 3309933) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023593) (lf 13893198023) (lf 16040943847)) (node (node (lf 99517145063587) (lf 16912449541) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472861) (lf 52232909905947) (lf 1720444884026638398))) (node (node (node (lf 1679533) (lf 3227941) (lf 1679533) (lf 1679533)) (node (lf 1053944579064422562) (lf 119858042454056) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570650179) (lf 141302345490641)) (node (node (lf 10671546515) (lf 3342667) (lf 10671546515) (lf 10671546515)) (node (lf 3959840787) (lf 123159530176596) (lf 3959840787) (lf 3959840787)) (lf 50033081278531) (lf 128108608659657)) (node (node (lf 14966579355) (lf 3424633) (lf 14966579355) (lf 14966579355)) (lf 1116998273120780468) (lf 15101206733) (lf 17248936145)) (node (node (lf 56627600613411) (lf 14630469639) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956079) (lf 51133398294605) (lf 141304224751841)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 12483436602) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 105015911309471) (lf 139103322218709)) (node (node (lf 927837191354318982) (lf 3309873) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719403) (lf 139650057355316) (lf 3288719403) (lf 3288719403)) (lf 125908377182403) (lf 106993846205060452603936802)) (node (node (lf 102815008792731) (lf 3539291) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835849238) (lf 126459138850916) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5167996997) (lf 7449960547)) (node (node (lf 1008911880453079184) (lf 3539327) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 35738222026805) (lf 121510330671253) (lf 17181909224))) (node (node (node (lf 1613957) (lf 3293455) (lf 1613957) (lf 1613957)) (node (lf 128104984289447) (lf 15704662122) (lf 128104984289447) (lf 128104984289447)) (lf 11806208974138999439392) (lf 69825498701903)) (node (node (lf 3422773267) (lf 3391803) (lf 3422773267) (lf 3422773267)) (node (lf 16040452267) (lf 119859250413626) (lf 16040452267) (lf 16040452267)) (lf 12027736542807803314182) (lf 61029942616103)) (node (node (lf 6241361941) (lf 3457381) (lf 6241361941) (lf 6241361941)) (lf 35737953558553) (lf 7449747535) (lf 1639368545190641708)) (node (node (lf 29139809902627) (lf 14630469637) (lf 29139809902627) (lf 29139809902627)) (lf 95509714830349899919622172) (lf 5704851481) (lf 1144052859522465978))) (node (node (node (lf 630801) (lf 3440925) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 15301640216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 17114587343)) (node (node (lf 99516339626131) (lf 3539267) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686313) (lf 138551351017536) (lf 11879686313) (lf 11879686313)) (lf 110514274869385) (lf 66527500755045)) (node (node (lf 6375612447) (lf 3309935) (lf 6375612447) (lf 6375612447)) (lf 94300641436780481642561560) (lf 16040714439) (lf 17114718439)) (node (node (lf 125906229436579) (lf 196615) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697964) (lf 12765570287955625000986) (lf 17114718431))) (node (node (node (lf 647185) (lf 3227943) (lf 647185) (lf 647185)) (node (lf 4094009387) (lf 128654135607336) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 123709890896033)) (node (node (lf 18143619768341) (lf 3211601) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464596172608782356) (lf 136353669906516) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12175256455500821782594) (lf 15638257833)) (node (node (lf 8191210140627843104918) (lf 3539321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 5704933443) (lf 17248886961)) (node (node (lf 56628540137507) (lf 15435874311) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705591) (lf 68725718605853) (lf 141304224555201)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 13422960712) (lf 26940786663461) (lf 26940786663461)) (lf 7084410014100092207262) (lf 139103053717709)) (node (node (lf 401425) (lf 3391797) (lf 401425) (lf 401425)) (node (lf 3154468903) (lf 116560447045686) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 6778806309)) (node (node (lf 837756402579759250) (lf 3318163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642742935) (lf 139653278580836) (lf 105015642742935) (lf 105015642742935)) (lf 630853) (lf 7181459499)) (node (node (lf 2885984291) (lf 196613) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 120960574849172) (lf 140754200363192))) (node (node (node (lf 581639) (lf 3178773) (lf 581639) (lf 581639)) (node (lf 128105521225897) (lf 16912621692) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744829) (lf 12913153249393756454942)) (node (node (lf 10403094675) (lf 3522875) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 128655343566906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486189767) (lf 13208337187768711561254)) (node (node (lf 10537361557) (lf 3424615) (lf 10537361557) (lf 10537361557)) (lf 66524279136281) (lf 6375989319) (lf 69826438324327)) (node (node (lf 29140078370853) (lf 15301640197) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 8120967193) (lf 17249050845))) (node (node (node (lf 630813) (lf 3244321) (lf 630813) (lf 630813)) (node (lf 129204361732267) (lf 16912449560) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933327044768) (lf 6510338141)) (node (node (lf 810733704834072708) (lf 3342661) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691421747) (lf 123158724870216) (lf 3691421747) (lf 3691421747)) (lf 936859236700815496) (lf 66527500754985)) (node (node (lf 6375596055) (lf 3391859) (lf 6375596055) (lf 6375596055)) (lf 106115288719529) (lf 53331750412365) (lf 17114718383)) (node (node (lf 125906229502117) (lf 12214255623) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808193998979228) (lf 14967087323) (lf 17249067261))) (node (node (node (lf 385055) (lf 3424553) (lf 385055) (lf 385055)) (node (lf 401453) (lf 100067638165556) (lf 401453) (lf 401453)) (lf 55530236715075) (lf 9445746397716005126304)) (node (node (lf 2214797333) (lf 3375445) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447573) (lf 125358956118106) (lf 103916265447573) (lf 103916265447573)) (lf 129206509478091) (lf 16712016101)) (node (node (lf 53330676293663) (lf 3391869) (lf 53330676293663) (lf 53330676293663)) (lf 33539064422427) (lf 12470404363979179180050) (lf 130857454665904)) (node (node (lf 88859811120685952352403462) (lf 16644104312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672799) (lf 68725718556749) (lf 17248821441))))) (node (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (node (lf 127005338443943) (lf 11274616849) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117051) (lf 123709890977997)) (node (node (lf 1433745) (lf 3195179) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 119858847760436) (lf 11611234469) (lf 11611234469)) (lf 97926090784102505085681668) (lf 6778806339)) (node (node (lf 50031738724379) (lf 3227993) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167217803412) (lf 139652607492186) (lf 101167217803412) (lf 101167217803412)) (lf 981897982156300482) (lf 128108474212521)) (node (node (lf 87045020344130017658339344) (lf 3539325) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11584834534455804051498) (lf 51132995624981) (lf 811059))) (node (node (node (lf 73733) (lf 3260685) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582308) (lf 15033171985) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371806279240076607646) (lf 9298167940976811278492)) (node (node (lf 1712273) (lf 3359031) (lf 1712273) (lf 1712273)) (node (lf 7449600047) (lf 128655075131446) (lf 7449600047) (lf 7449600047)) (lf 8412670172896167501956) (lf 15571132580)) (node (node (lf 1946378261) (lf 3490145) (lf 1946378261) (lf 1946378261)) (node (lf 104465886920854) (lf 136355146301546) (lf 104465886920854) (lf 104465886920854)) (lf 14027432133) (lf 8389484645)) (node (node (lf 6644129827) (lf 12214902838) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 1622166) (lf 2072763))) (node (node (node (lf 1122313) (lf 3227927) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 12214255640) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744817) (lf 17114603743)) (node (node (lf 46732801122323) (lf 3375425) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215908654132681342992) (lf 116561118134336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8486430125394151096454) (lf 131407143297191)) (node (node (lf 12684861589) (lf 3457387) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 14027448519) (lf 69826438291535)) (node (node (lf 88255274378863047984037892) (lf 15704563818) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138589) (lf 52233044189211) (lf 210015244632158))) (node (node (node (lf 1679505) (lf 3457315) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 105564391079976) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570601027) (lf 123710025212113)) (node (node (lf 30238650343447) (lf 3375433) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 138551887888456) (lf 3691405347) (lf 3691405347)) (lf 50033081294923) (lf 66527500509225)) (node (node (lf 14966595743) (lf 3252619) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 15101206735) (lf 17248936169)) (node (node (lf 8412526040113757855876) (lf 13422878792) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356211759) (lf 53332555817037) (lf 17249067201)))) (node (node (node (node (lf 548899) (lf 3326211) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 12214255633) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117039) (lf 139103053766869)) (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 128654940913716) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 6913024035)) (node (node (lf 10404224882845128286226) (lf 3391835) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947558) (lf 136354475212896) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1053962173398212802) (lf 136904835670185)) (node (node (lf 123708011454621) (lf 3441023) (lf 123708011454621) (lf 123708011454621)) (lf 11584834533905444192282) (lf 5704818709) (lf 8121032761))) (node (node (node (lf 1122437) (lf 3211535) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 15435874321) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568160) (lf 53332690034767)) (node (node (lf 5570207763) (lf 3522871) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 105565599039546) (lf 16040468655) (lf 16040468655)) (lf 56630151028807) (lf 1892455)) (node (node (lf 4093911069) (lf 3375461) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813337) (lf 139654620758136) (lf 31339772813337) (lf 31339772813337)) (lf 1695823) (lf 8389484589)) (node (node (lf 11476983971) (lf 13422862408) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 8120967253) (lf 1925339))) (node (node (node (lf 900799099506311300) (lf 3195163) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831894059) (lf 14227767320) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728433) (lf 14967070927)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702697) (lf 126456722931776) (lf 11879702697) (lf 11879702697)) (lf 99135754491495030974873608) (lf 1071984270166769830)) (node (node (lf 1302559) (lf 3342701) (lf 1302559) (lf 1302559)) (lf 66524816023577) (lf 14966972619) (lf 17114718443)) (node (node (lf 125905424130211) (lf 17046683653) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971885) (lf 52232909840411) (lf 1720444884026638398))) (node (node (node (lf 918828892453732484) (lf 3309861) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 123156577386536) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 123710025113761)) (node (node (lf 12282159251) (lf 3359055) (lf 12282159251) (lf 12282159251)) (node (lf 92484965266054652776169490) (lf 125358553464916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 58829174300739) (lf 128108608659625)) (node (node (lf 12819095703) (lf 3449251) (lf 12819095703) (lf 12819095703)) (lf 1116994424628740264) (lf 15101206729) (lf 17248936113)) (node (node (lf 30239724216359) (lf 14630838362) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956063) (lf 68725718605909) (lf 141304224751809)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 12885426193) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551866551) (lf 123709890928797)) (node (node (lf 1187857) (lf 3195187) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 102266795671606) (lf 3288719399) (lf 3288719399)) (lf 117111747322053) (lf 1876069)) (node (node (lf 102814874558611) (lf 3178845) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579116744491030) (lf 128658162139236) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241755211) (lf 7449960523)) (node (node (lf 1008911880453062800) (lf 57349) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 35738222026781) (lf 14765695172) (lf 140754200363192))) (node (node (node (lf 73735) (lf 3326223) (lf 73735) (lf 73735)) (node (lf 101716168335497) (lf 16643981329) (lf 101716168335497) (lf 101716168335497)) (lf 106115691421881) (lf 69825498701855)) (node (node (lf 5570256915) (lf 3440955) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 123157785346106) (lf 12819226791) (lf 12819226791)) (lf 13490512067) (lf 61029808365607)) (node (node (lf 6241624093) (lf 3539301) (lf 6241624093) (lf 6241624093)) (lf 66524816023607) (lf 5302214727) (lf 1639378441197944876)) (node (node (lf 55528088969251) (lf 14630821978) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187765) (lf 8120868889) (lf 2072701))) (node (node (node (lf 368645) (lf 3490077) (lf 368645) (lf 368645)) (node (lf 10994736881380318609451) (lf 15435874328) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933595545776) (lf 17114587295)) (node (node (lf 117108525670547) (lf 3178821) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460909) (lf 139650862661696) (lf 12953460909) (lf 12953460909)) (lf 128107132035269) (lf 57731273498697)) (node (node (lf 2080595991) (lf 3342703) (lf 2080595991) (lf 2080595991)) (lf 106115288719541) (lf 16040845519) (lf 16040911055)) (node (node (lf 99517413531813) (lf 1105944) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697948) (lf 12765570287955624935450) (lf 17114718399))) (node (node (node (lf 253959) (lf 3309863) (lf 253959) (lf 253959)) (node (lf 368683) (lf 136350717116456) (lf 368683) (lf 368683)) (lf 13624729795) (lf 1153045214564942032)) (node (node (lf 1677910037) (lf 3162451) (lf 1677910037) (lf 1677910037)) (node (lf 11363446580124630417428) (lf 138552693194836) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175328513094859710530) (lf 136904835915977)) (node (node (lf 1318945) (lf 3187075) (lf 1318945) (lf 1318945)) (lf 34638710399019) (lf 5704933395) (lf 15638077617)) (node (node (lf 56628540203047) (lf 15704342535) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705583) (lf 68725987057749) (lf 17249018081)))) (node (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 14227767313) (lf 57727649128487) (lf 57727649128487)) (lf 9371810785588751548590) (lf 139103053717661)) (node (node (lf 663569) (lf 3424565) (lf 663569) (lf 663569)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (lf 7822338331541218279556) (lf 7047258149)) (node (node (lf 981871590655615122) (lf 3342687) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954168998) (lf 128658296356966) (lf 104465954168998) (lf 104465954168998)) (lf 761933) (lf 7181262891)) (node (node (lf 6644080675) (lf 1089560) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 120960574849172) (lf 140754200363192))) (node (node (node (lf 1122439) (lf 3195157) (lf 1122439) (lf 1122439)) (node (lf 6789194545579406164104) (lf 17046683665) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389105) (lf 15101321435)) (node (node (lf 10403111059) (lf 3277117) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (lf 15503794375) (lf 13208364209916567142438)) (node (node (lf 14832345243) (lf 3457383) (lf 14832345243) (lf 14832345243)) (lf 35737953542185) (lf 7449731143) (lf 61030076833871)) (node (node (lf 55528357437477) (lf 15301910628) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 8120770585) (lf 17249050813))) (node (node (node (lf 630829) (lf 3277089) (lf 630829) (lf 630829)) (node (lf 102815948431523) (lf 17046683672) (lf 102815948431523) (lf 102815948431523)) (lf 9445602263833815416992) (lf 6510338081)) (node (node (lf 954848892909928580) (lf 3162439) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959857203) (lf 125357748158536) (lf 3959857203) (lf 3959857203)) (lf 8560226109437932765320) (lf 57731273269289)) (node (node (lf 6375858207) (lf 3424627) (lf 6375858207) (lf 6375858207)) (lf 136902151184567) (lf 12396576851988690042896) (lf 131407411994799)) (node (node (lf 6641602578041397330052) (lf 12214919222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1564735) (lf 14967070875) (lf 17249067257))) (node (node (node (lf 647199) (lf 3457321) (lf 647199) (lf 647199)) (node (lf 4094009381) (lf 102266661453876) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 1153045214564843680)) (node (node (lf 1677893641) (lf 3391829) (lf 1677893641) (lf 1677893641)) (node (lf 101716973625493) (lf 126458467762266) (lf 101716973625493) (lf 101716973625493)) (lf 120410282221763) (lf 15638241481)) (node (node (lf 35736342732825) (lf 3416479) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115755) (lf 1744981) (lf 140753461969072)) (node (node (lf 96218610196643) (lf 16912449543) (lf 96218610196643) (lf 96218610196643)) (lf 96111964126363120197550110) (lf 68725718556701) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 548871) (lf 3227907) (lf 548871) (lf 548871)) (node (lf 127005875314855) (lf 11275477032) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372719) (lf 139103322218715)) (node (node (lf 1695889) (lf 3244331) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 123157382692916) (lf 12684992683) (lf 12684992683)) (lf 97926681115943860034904068) (lf 6778806307)) (node (node (lf 32437673615379) (lf 3277145) (lf 32437673615379) (lf 32437673615379)) (node (lf 103366241058964) (lf 125359358771296) (lf 103366241058964) (lf 103366241058964)) (lf 1053955576194228418) (lf 16712016073)) (node (node (lf 87046200935750735069642768) (lf 3359103) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11584834534455804051482) (lf 46734814781461) (lf 679987))) (node (node (node (lf 172037) (lf 3293453) (lf 172037) (lf 172037)) (node (lf 89464347826474012186542088) (lf 15033573472) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1581121) (lf 9298154428528259072156)) (node (node (lf 1543675923) (lf 3408183) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 136351656640566) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 127558718357668)) (node (node (lf 4093878299) (lf 3514795) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 138554169589866) (lf 1515577) (lf 1515577)) (lf 14832771277) (lf 7181475917)) (node (node (lf 87650737709102135901454371) (lf 12482723845) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311925) (lf 14899789974) (lf 2089195))) (node (node (node (lf 40134926082057) (lf 3424537) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 12482723864) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171377) (lf 15101321375)) (node (node (lf 29139004497941) (lf 3408193) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 119859653066816) (lf 106114751783085) (lf 106114751783085)) (lf 1646665) (lf 130857454854342)) (node (node (lf 14832345237) (lf 3506539) (lf 14832345237) (lf 14832345237)) (lf 66524279119897) (lf 14966989007) (lf 69826438291503)) (node (node (lf 88255274414894044026257412) (lf 16643981317) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472885) (lf 51133398278171) (lf 210015244632126))) (node (node (node (lf 1417373) (lf 3522851) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 109962437656616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 141302345490653)) (node (node (lf 10256524826167014998022) (lf 3162443) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3691405331) (lf 139651399532616) (lf 3691405331) (lf 3691405331)) (lf 50032947060803) (lf 15638257893)) (node (node (lf 10671579287) (lf 3375481) (lf 10671579287) (lf 10671579287)) (lf 136902151184553) (lf 123709085556937) (lf 16040927441)) (node (node (lf 1368103) (lf 14227767303) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 68725987057755) (lf 141304358772929)))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875364007) (lf 12215001142) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117023) (lf 121510733455517)) (node (node (lf 1695903) (lf 3211569) (lf 1695903) (lf 1695903)) (node (lf 846773498580123812) (lf 136351522422836) (lf 846773498580123812) (lf 846773498580123812)) (lf 117111747289283) (lf 7181459523)) (node (node (lf 10404368998033204142098) (lf 3440987) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835947542) (lf 138553498501216) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1679437) (lf 9150634525732254580904)) (node (node (lf 864779649745649808) (lf 3473791) (lf 864779649745649808) (lf 864779649745649808)) (lf 855787295844155546) (lf 51132995510293) (lf 206716307046456))) (node (node (node (lf 1220741) (lf 3244303) (lf 1220741) (lf 1220741)) (node (lf 128104447402149) (lf 15436226662) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779502624) (lf 69825498701915)) (node (node (lf 1812127763) (lf 3211577) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 109963645616186) (lf 11745452199) (lf 11745452199)) (lf 56630151012419) (lf 61029942616163)) (node (node (lf 6241394717) (lf 3391845) (lf 6241394717) (lf 6241394717)) (node (lf 66524279136309) (lf 139654889193596) (lf 66524279136309) (lf 66524279136309)) (lf 5436465227) (lf 8389435469)) (node (node (lf 93469629776035) (lf 14227767301) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810909) (lf 6510256153) (lf 1925307))) (node (node (node (lf 237585) (lf 3244315) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 14630469656) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728417) (lf 17114587355)) (node (node (lf 83418980732527781374738436) (lf 3424579) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460911) (lf 128655746220096) (lf 12953460911) (lf 12953460911)) (lf 114912455614661) (lf 130857387475110)) (node (node (lf 2214846491) (lf 3211631) (lf 2214846491) (lf 2214846491)) (lf 66524279021593) (lf 16040714443) (lf 16040943823)) (node (node (lf 99517413499043) (lf 1187847) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 50033349713947) (lf 17249067247))) (node (node (node (lf 253969) (lf 3162407) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 125355600674856) (lf 3288703019) (lf 3288703019)) (lf 97322144410151951708749891) (lf 141302345490593)) (node (node (lf 12282224791) (lf 3490127) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 126458065109076) (lf 1482805) (lf 1482805)) (lf 58829979639883) (lf 16712016103)) (node (node (lf 14966579351) (lf 3473785) (lf 14966579351) (lf 14966579351)) (lf 1116998273120780456) (lf 8265082710607389065360) (lf 16040730801)) (node (node (lf 56628003282983) (lf 15033171975) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148527) (lf 51133398294557) (lf 17249050849)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 12886089792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833775) (lf 139103322218701)) (node (node (lf 139273) (lf 3277107) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 105565330604086) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 7047258211)) (node (node (lf 102815008776339) (lf 3277149) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 136354743648356) (lf 105015777091735) (lf 105015777091735)) (lf 630859) (lf 7449960491)) (node (node (lf 1335331) (lf 1187845) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 14765695124) (lf 17181909176))) (node (node (node (lf 188423) (lf 3490067) (lf 188423) (lf 188423)) (node (lf 128105521160359) (lf 16644186232) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421873) (lf 69825364451407)) (node (node (lf 82814444134824463330082835) (lf 3473723) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452263) (lf 125356808634426) (lf 16040452263) (lf 16040452263)) (lf 127007083520195) (lf 13208364209916567371846)) (node (node (lf 85837127663781805736280084) (lf 3359079) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772715033) (lf 6375989323) (lf 1639378440795291692)) (node (node (lf 29140078338083) (lf 15033171973) (lf 29140078338083) (lf 29140078338083)) (lf 106115557187757) (lf 8120967241) (lf 8389369917))) (node (node (node (lf 630789) (lf 3522845) (lf 630789) (lf 630789)) (node (lf 96218878664867) (lf 15704342552) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595545760) (lf 9371954918371161129118)) (node (node (lf 117110136283283) (lf 3227973) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460905) (lf 116561655005256) (lf 12953460905) (lf 12953460905)) (lf 114912455598217) (lf 57731273498665)) (node (node (lf 4228112411) (lf 3482023) (lf 4228112411) (lf 4228112411)) (lf 101717107974313) (lf 8781650092566125297862) (lf 16040911023)) (node (node (lf 125905692598437) (lf 11274616839) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401632412) (lf 12765561280206010400794) (lf 17114587327))) (node (node (node (lf 385031) (lf 3375401) (lf 385031) (lf 385031)) (node (lf 3288703013) (lf 138549740404776) (lf 3288703013) (lf 3288703013)) (lf 111063963566275) (lf 1013431976714698912)) (node (node (lf 2214797335) (lf 3227987) (lf 2214797335) (lf 2214797335)) (node (lf 11363464594523139899412) (lf 139652204838996) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 113813212455107) (lf 136904835915945)) (node (node (lf 35736342749209) (lf 3219847) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399003) (lf 6107586627) (lf 140753462165712)) (node (node (lf 88858040197222780681601030) (lf 15704580202) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705567) (lf 68725987057741) (lf 17249018049)))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 14228267092) (lf 57728185999399) (lf 57728185999399)) (lf 9371810785588751548574) (lf 9298167940976811344076)) (node (node (lf 1187977) (lf 3473717) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 123157516910646) (lf 7449468971) (lf 7449468971)) (lf 8412634141899923931268) (lf 13134550210374361710628)) (node (node (lf 981886983952629915) (lf 3375457) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465954168982) (lf 136354877866086) (lf 104465954168982) (lf 104465954168982)) (lf 14027432139) (lf 61030076801067)) (node (node (lf 2886000675) (lf 11274616837) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 14966907031) (lf 2089213))) (node (node (node (lf 1237127) (lf 3227925) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 17046839422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389089) (lf 123710025195727)) (node (node (lf 84672462880915) (lf 3277119) (lf 84672462880915) (lf 84672462880915)) (node (lf 35737416622121) (lf 138550948364346) (lf 35737416622121) (lf 35737416622121)) (lf 13893165251) (lf 13208364209366475784230)) (node (node (lf 10805813397) (lf 3539303) (lf 10805813397) (lf 10805813397)) (lf 35737953542169) (lf 7449862223) (lf 61030076833839)) (node (node (lf 55528894308389) (lf 15435874309) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 1549291054011318296) (lf 16980353213))) (node (node (node (lf 9887797121271134814212) (lf 3359011) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204227498147) (lf 98967321215016) (lf 129204227498147) (lf 129204227498147)) (lf 1597507) (lf 6510321745)) (node (node (lf 954862087049461892) (lf 3211591) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557187619) (lf 126457259802696) (lf 3557187619) (lf 3557187619)) (lf 1044945627757707400) (lf 66527500738633)) (node (node (lf 10805829787) (lf 3473779) (lf 10805829787) (lf 10805829787)) (lf 136901614297257) (lf 123709085573325) (lf 140203773452495)) (node (node (lf 8412490009117514285188) (lf 12482723847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244535) (lf 999920078253801626) (lf 141304358969569))) (node (node (node (lf 647215) (lf 3506473) (lf 647215) (lf 647215)) (node (lf 368677) (lf 105565196386356) (lf 368677) (lf 368677)) (lf 55530505183301) (lf 1153045214430625952)) (node (node (lf 3825410069) (lf 3424597) (lf 3825410069) (lf 3825410069)) (node (lf 103915996881045) (lf 128657491050586) (lf 103915996881045) (lf 103915996881045)) (lf 129206375243971) (lf 15638241449)) (node (node (lf 53328528777241) (lf 3441021) (lf 53328528777241) (lf 53328528777241)) (lf 34638576115739) (lf 6241820755) (lf 1153052362061512880)) (node (node (lf 100616656707747) (lf 17046683655) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405495) (lf 105180088500219139439820828) (lf 3162371))))))
set_option maxRecDepth 524288 in
private def p2456250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbd268bc1f10d71343650f86671a1a28dc68b879297cf07c43c486b917ce256a68ec30d1a372634454c96d1151345e68b8a029a331bec5154d178e0e16cc50d4d15931a344e4b6893a9a2306fc1788bc51705343e3c489591036226449682f50b1a1a7a686cd09143d342e06085909a1316d45014d0780c2266407680dc9a0b0d645054d0383e2281a680c1bf05f12ed60df8bb499ff1d343be4cfd8e721ada67dc0a3013e0d7c65b4cf986ca1e5267bc20d0d9d33d610686ca99e71e943d18a13144633c61f18be499df264c465c42d103320644654ced8e761ada675c2e3061d33a61ac830099cf028c04f835f048d339639d86b899c71ce435c4ce18bc2166a66fc4f10bb133761ef830e99b71fbc3e04cd983e21aea66bc6ef0fd21e52401c97710052d860c18432900b201423e8b6096b72d6c0404cd584fa09dc2194cd385b60c3a668c7210a2e13ca667c73b1901333606382f299970e4c2164cc986820b741c982f0998f1be4363481f903e017a662c7630ef9330e05280a30f01200631587cc8fff20043ff4cc18816116a65fc3a70f7132f606582f292a702043a488331236254a125c24b049e174c2e88105021613c42748b5487ab11cc29084a287a70f5403383d299771ee44bc881b130e2d2a65cc56b0f0132de1038244979f0f2c5e74cb58a4a1a8a659c75704161b22658c35b063932be0c686190cf1322e2618c8a995b14a424e4cab898232a436385a90eae1d5407780929953008426086c70d961d5c1084ca78a52128a652c7570efd328e05080a50cfa289a4dec6d1006200cc4d686e30d4e26f2650cca115be1b8c5384ca18daa1b5c5334c9f8f3e1e8c596862f160132760b0816d08b1326e1e3830298ef12ec363489b98ee226a64cc7530eed31ae32186749147228c635878e992f0b5c22a4c958f020ab43bb4c93839a1a92648c2070641323e3218c8d8972169a645c7550d8d3226379877a990f079c3674c8589261a8a641c1d30d49312e62589c299030fa43e34c7f83ce1b2263ec3270f2d31ee193879898f32ef44bc4c7792fa21e263ac3a7177131ce1f487c898e326fc62989ba917f02041fe883112a222fa299c1d917a514c6298853298170d846054c6f897a13825ecc36117b131b630987c098d720644b94835876a0c02407c081101e20d2634c39d070d317e62f87c498cf11c42624c658e8a1f12631c2db05e931861ac879891032064440487b92da21ea62fcbbd125931761af8c5b8e121e6262ccb410f71315e3848bc898ab01b424d86a898a700ac0148bb498a3102c5f04b4196822272627c6810d6d313634086ba98971c944dd4c4987fe0c7a623c2070d9131164978878988712f43634c41977a247a61fc2b50125204640888c7085930f637d879298771bbc3c94c398c6e1d043e64c3786b21e5a61acc31118d14ce29987c498670d8c3cb4c3192fa226a617c63d0b4530b62b68c2b8e161e02497c97d125d30a65a788769093249c4244c2798321e3a612c7070f25308e31584bd0b4d308639d86be983f184460ec4950b2922964528989118925ae409896a98372234425c975109530664b5896d1191305e3868bc8982b16ec4e34c138f9214fc3e34c118102043c416884d92ee2132606cc0d1131303e27b8476981b206c4c387c898170b5c22d4c0996d21aea603c1d90e0a1a92602c359063d21f61cb87b8902b205443e4c038f1222644c4895898031d4c3bc4bff891e16525fec89917f7206c4c387c497f306ac1334bf78f722fd64b48bf392fa25ea5f8c7f90f252fbe32385a297db0d8c3ca4beb8fba1e4a5f4cb4f11312f9e408893897cb18bc3e44be38c56168a5f0c355063d2f7e2b6867c97bb19142d14bb3976621f25edc1d90d492f6616b845c97af0e4c1c24bd59032228a5e9c6ff0d492f4640d89870f8d2f3e1e4806c979b25a44be889b05e924061ab8320902f205c4804bcb8fda1e5a47ec97d11f92f261b28798978f1a7c5e2c933113d2f0e24c86aa97831f1c5dfc967177b26244c34bbb926e259a5dcc5e70f712ede25686b6976b1a0434f4bb392ae25ba439c96510e52ec61ae8794975f0e14458c81b11612eb616e8bab8052009c17a4ba986ba1e5a5d3c4bd0b492e9625385a497471bf45d0c49909c52e7e3748792973b0d8c3fb87949737191c33e4b99897a1b2a470c96511c12e5e3448788972b1f9c322867c96e32dc444d4b938ae226ba5c8c35906412e3e3778b8d8fea1e4a5c5c4bd0dea1b2a5c4c851111325444444b8785ba0e741784b85913224de4c489369707120434f4b818fbe1e5a5bfc3c300d92df616d8987131a206c4098899118a22a4179842d01e60c3a5bdc5530572024a5bcc6830e412dde4c4887696eb154c2d04b73925e2dc64be896896df29440658a8696db0c3435c8b6b91562da64ab893c96cf030417a4933902a24ca5b2c1f106192d8e25385a096c3200c0074b5f8e1a1e4a5aec4790b312d6e4168b5980be2d5e40288208fff1ffc0074b55801e017c3ff8975103d2d4e1868b5192ce2d3e4c488a4969b2d3441548e791ce2d364ba88f096970fcc3e34b49897a16825a3c1f303ea2d160078081100625dc4164b43905a02025a0c81312fd2cfe25e8b3d840e1b2a59dc1b10d512ce624986a8966f126456d4b3589321a8a599c341152d2cc6197833514fd) (q (ReplayFast.packedGroup 6 0x1e6a6e0c70d0f3136fe25f85a09b7b140c23b4dbb8e0a1a8a6dcc7fb0ada1dfa6dbc56d0f0136d624b86a291bb25d446e4db3840e0c7249dc96d12761ae26d8caf51b5f1e845784dad85c60fcc1c34dab96961f1c6d4c3e3152d369e1068324883f05b40b885a2883b107c046841c9b4b24ec4b6898d0f8d368e5b882f09b43187430d806c9b3f185c30c806c9b3b01a403583d09b371b4c3c78bbb0d7536661828301028a03726cbc7a90f622b026cacb050f562aca6c9cabb072e2b3a6c8c0330d4d363e1988d8d85c60f7c1864cf98e1233e26c5c95b0f112db63448b6c9aeb07c46ba86b69b131f7461d4c3f808230fa6c3c2cd0eb61dfa6c2c02f006616626c1c2ab0ef9360616e82db152935fe3408683163931166228226905725d44154d7b88e6141a6bcc2dd05e135d65b5830c9abb178443e4cc58e961dea47fc96d11fd24c64b689308c5318a43d18b76908f25b442348119aba263a314c811141e28ec6bd8a3716ee193c2f085a301c218a46628a0a9ad31f843cb4d5787d22742662c7ad0f6228cc5098cc5073a32ec1f9873b13a228bc50b8d2b8fee30ea651c3690f3118a65bb86290c06289c6bd8a370c9e20445018cc5141e35e42d180e11476328c683c7f71865328e5078a1703060ccc3d88a13072e0b8c21688a5061d18a63278d7b146e0294050806100ca355c31449d185b632fc1948d68902335ec51b8b770c9e178440886590c06328c50f85a30ff2341c5018a171476018c03089d114160d6418187b107ad27461d380cb067e32fc4bf896d113a0bcc16e8d74902335ec51b8b770c9e018403285e10c52168c2d080ed1afa204466249998df61e62408ca3b0f86280c5138a170306021404189d1010e20444cc87990e121c1c262802104260c743d88420933328bc030899913a2021c1ac835f1416036c5038cbf0b3225fc23c8c6712da354c4988a2b12f71a0436b8d2a90231f0c50b8085010626644e884c1004608343d88a13084221f41cb83e3063a25ec19388109afb0d743fb87969af72ddc50185bb0b6a289c3018a1e9a1b0f746864d7987e635d26bbc6890e76345a6bac7b1142535a64bf88a9061d22b646688ac9abb2da435b4ba18da62e845154d2d83b21aa2662c7a9147d2dde32780a5014201840328b770c42189c3dd867c96ef331451b8d5d0c26289c3278b770b4212f46964b779ad22dda6b9cbbf0f8935c66a887c896ef331451b8a2f16ee28ac34086d31aba184c5138a230c9e35cc6b7493d92de255c49e8d709ae718bc6b687c5131a25b449d8d7196c61ada662cd5d198a35be3cf8a3e998b35a46ae87c30f4202940518085010e30ec6624d038da21c246814d6d814a028c68c4d6b81c2168a6b4c7bb1ab9359e68a87c49abb193c05280a100c20194312867d1aba1fec3fa8a171a6228da6aec64f014a028403080650c4a19f43fa8a371aba1b4451d8b7714561b4c5178d65814a028c392877b0e9628ca6aec64f014a028403080650c4a19f46ae8d638fea28da6b0c2010d913576327806100ca18945bb8a2b1476178405280a10cfa1e3c4b4897d0ff625ec50b887d1ab31c9469d8a129a4f21f45facbf50f1d2dde693806100ca1894313864f1ab2193c5bb4ba18da21b645d04b779aba28dc4e880870b42358426286fd16ed358625a8d609abb168425e8d5d143535866ad8a1a9abf1fec50b4d5d946e356e2de8a029ab302940508d578fea19f26aac6e90d91354e3808b769aa32efc3c74d4f898216826a6c0bd0b45340e68186b89a9731bc50d4d438dd62cd2693c64f014a028403080651a4e28dc6a18a270c4216dc50d8d498dfa2cd26a1c7ef0cf9349e05280a30fd2349a6a0c3e30f8d20be41780809a7f1b9c3514d398dfa1e02697c7f10ef9249649389249a1b03841874cff8dd21a92661c39d0f712e8650d8b77814a027c5d049878e121e4a40dccff1465204e3c4822716ee2562327cd3f1026193c3cb8a368c9f34fc6978a0f0c9e28fc3158d411035204e69f8d2f0c9e34e451d8a3f1a1a18ac2f08327102628dc40dc0a50146330c368878f12ce206c4c38d358f8a346639c877c9027283c3c98d350b4a129c68c881318e6350c50b83631415204e368898d102624ec38486ef140e28bc66cc68119b134d63c986fb0e0e34d26a1c2db064e028c05087c918e60f7450b845906ce0e4450387b9037e26145ea82f09a7f193c04380831a7d350619d8a029a5f193c51f8d39147618ac2f08d2f146e35041938d31142e350c05180a108b611741ee83910f92351e63c87b89a8335046978a37014a028c3c786d11a861e026a2cc790f89350e6978a370cce34de69b8a269a83193c51f862b014a028c043808312ce206c4c387c50e7234fc3be4d2f8c9e021c0418d2f0f2e34fe3338d3c9a5f193c51f8d39147618ac2f0808701060d741ac8a1714160e9c3dc89791036261c3e287391a5e1fd469ec5db0cad34ee3d78a329a73343404380830c1a184c32b4d378b76280a69ac08313a201944cc80f1003e02e424f8598974b03845d24d3385b60bc267ec4a719f92d760608b5c9a630d34501464f80c20194322864f0f3e1892697c0a501461df2696c5b7143534ae0df869e9a531fa437787809a4f1bec3c04d0d80ca018468685db0c413496052809f1a4712f437a84e09a4316bc5014d1f8196) (ReplayFast.packedGroup 6 0x38ee5528725154138e653685b714cd38de1a78047045538d658885e7160938ce58d86e114f138c60b281909c5f0acc15b81ae8417082c3674e2d962e379e3928b249ba31bc43634da98aa2153423b4d9b808600fc2d24d91948e27dc522450d8a9a1432688c1830cc533963448ce493f734444fd4d8b87c60fcc54b4d118f9227dc6d44cd996521c9458d49fb955a31cc54a4031806236424fbc3f30f9127b652e8b1113d316e457349e595722a8c17183f30709277658d8a791646336455549ad935a27564ea85b70b7a29424eacadb0b76292a4d6cb0d14b216e457149a5892a136a4c4c48b09b525f64be8a61066629024bec349066229124bbcb070b76294a4bacb070bce2bea4b6caa112b229ea4b2c9630c4a16524b1c599028e16524b0c0ed063d257e034811a92bb010c02086ce925306ac4944959837e2e1a4abc30506060a340ef49518dea1e624a4c2dd067a06fc178492b87be0cc42154929850a0772493c2e307be0cc40f8830d114a10aa011c9b10045246e4d2891a92232724488490d938a2432485c9ad121524164ce8904918726d4461403d805a00f2049c0311ba1012e016804a809b00b40264025812e00d4012401b8036024a00cc0190125005e00b8092804727a4011491b93ba008a488c9fb004524364fb802292172794011490593aa008a461c9ed0045022e04580228113022401140438086008a020c041004500f601e8022807f00fc011405f9186017a007c8c3001d020648d80809017246c40548439236210a349c9510d2520964a88824901b2544406480992a22022432c96510c9201e4b2880691f32594482486b92ca21aa422c965108920fe4b2883e903b259440e485792ee215a47bc977129123a64bb88e8910b25dc442483d92ee20f2433c97510cd220e4ba888290df25d443748d192da2342430c96d10c1214e4b6885291eb25f46c5485592fa2152477c97d121922ce4be88b2919f262446748639312218a41bc989106d23364c4890a9073233441c4137919a04da05bc8cd016d22ee46688ba8a83249c2a0485f924e217a419c927106520a6493882891db249c48841a792ae069a3c4c9630f11234e4b0878891a325743c448cf92b21e2244bc95f0f111a4e4948692912b24ac349457b91f215ea433c8f50af5219647b857a8a8323bc2a0486391da1502237c8d308dd2186467846e90bf234423742ed912e0bb242bc89505d9069e43281a690ab21840d3485390c6069a41cc867034d20de42f81a6826f215c09b483390aa04da418c853026d02de41c80b6905320dc05b408190660202412c8310101017e414805e9047208c02f480d904a017a007c80d001d202e405800e901320240074807900e003a5bec32d16f932be3718d109957006c6554ca9803632a25a3c039168d30863408d9a8abb1a2461044b38fe632ba073c03701cd0b1604d82c48587026c1614185813206120c3c099030d033e01380ce838f00a40e341c38052070a0e2c029038907e601c81f883ef00e40fb41fb807207ea258c03b0961121601d84b2809300ac2424025804a0122068c02701a1027604e855c890f00ac2434ddb8e021e626e8c2851bcd373e1b188349b2b0d846e84c678086319a656c033195933ee37b8cfa994f00cc65344c580861312250c033094115be052856e81b700bc06d40df805e037a06ec02f01b90b6605182d8831f02840c741938142064a025c03d009506560508194809b00f40264191814206425bdc04316f503c601f80f084230104108449d806612720f2c03103c908560208214842f010410b42138082084a251c0330945127e019849e894b00cc25241e38062078a0efc03103bd078601881e083bb00c40ee4d7b8a4235ea68ccd971b290f5601983d4972f060c19f842c92b725f44ad8b969783376c6e789e9143e100420180931c5e2bac7168af31c6227a450f8dcf0802100c049856505ae101457b83dd1a322f043688e2a9c63373c1ff8e259c4a2a6a716c2d71c5938be7108dcf05ae376c4f48a1f0802100c0498e2d8e1238ae3bc85490f0138a636581e71c4f0c3468d87c69c4b0cec5264e238dee1e62710ce1115e52f065e0878e9c3f05842d1494592ae251270ec4bd09b1386e2f0862b0ced386632d87c49c2f0d9c6e14e1585e222764b6889c9c27075c352494192fa2502416c6d10f3120867058741010220b44bb88210e5a1cac02f4e118b762932707c48d08ed373e6fb8af31b9e38067008ad6905720ac0404e0d8b6e2b5a705c5f91c130ebc3dc4e07854a0a8c1864e0587f6380e31a87c89c0316f45264dff818e0ebc1794dfd82660bca413c05f1236209a6fdcad70b6e2baa6fcc5e715d137de1b387f71b91377e38187989b9f377c1b38af31b9e0b5c3858a4d0b7636dc5754df5831a11626f9c68115d937c616b870b0ef1200e401800e91b3246c46c4def894e169a5abc05f16ae223a6e7cddf06ce373a46bc96511ad37b66218aee9bd706c43554de981820bca6f3c1ab03c537963928af09bc7125c3554de18ace19da6efca1f1362376c16b870b08aa0ee41db806d1bbb15a43c04ddb8fee373a6ecc62f1baf1cec3e24dd58aba2d365a680809ba712343514dd183b220d26e7caf3149a1fec2dd8aea9b9b18ac2d04dcb8ff61de26e4c7090f29371e38187949b8b0b5c3bc4dc38e1a))) (q (ReplayFast.packedGroup 6 0x1e4c53a86df0da6299c7618a709c8318bc7518a750f2e390461d8a709c830c9c34189d7133e0b7439d8e8d0f8a15e42bb898d1316264c4548d13127a206467286b70372129c40185a510e20384747832714c207dc1ae829514ca0e4c7204ea38b762902433ced70d4e219c5818b190c5e39ce73986d10dc239f63c98b2a9ce7303456989cb147227f47398b2b18761e5c590835d1d4539ce0df83450f1e25a44b38c31177a39f46bc486785ba219c739862b0c5e2bec5808683037e1e4c2d087970da2129c193893d127233b461d8afc9ce7219c73986d10f262c5c36b86e31dbe2b8a739c8671db63b9443c898b0f8a1cec7398c251dbf3b7c58f4e73981a1f1439d8ee90e821f241fa83f7037e1a0c776889f113224cc466869f0e4e1ca438a802b08f23bac2ca85e11ce6175461d81051ddf28b44f98b5a9ddb3ba43e287390f920fd41fb82dd1af20bd41cc80c11dd6165c6c285990c3618a46d0849f08e239242d0816f0cae151c61d877d05aa2b32775c9f9146a2b8c52c8081008e224c162822a9dcb219c76d8ee51dd30c9c773c3430f2e2962772c1bf0d060b7449e4ee18322116273ace7515393b6e58b87931db61c1c56e4edb8b72294a433c2dd0afa0d1476d862f15f626cc5108683037e1b843c78969125e30c447a869f05e20bd405687270e5211941cd8867103d3b6e76d8ee10da21b8436d8ec316253b861a282dd0f1e25a44b38bbd0f8a1cec77086831dc706fc49e4ee196263b7e3788ec29db73b6c3708edd8dca2b7276dc34505ba15f43c7896912ce24bc6188bbd0f921f141fb83f50e823b6c57d89eb14422b6434181bf104a233c34f82f5015a11ec2bd4edb868a1e3c4b48c3111de3b6c2db8adc9db70d1416e81bf05e21c541c883770f8217842ea4ed78d4e2cbc5498e631dae2cb43c9870713d93b5e58d868305ba29e40df8e33068a2d763c78969127b24bc618869f16ba0bd2353cc3d0d4e18ac49e8b1113de2c3c4db8a2514da2be45868a870f420d1431b8639161626b45a48ed716113b663528ec9159124f6353862b187a3b643178a6b150a2c0c58083450f422bfc76d8b4915fa1b6c39d8689127a1e3a76dc5b715b13b66353862b187a2cb44e689ff147a29e45978b0515261e841a2862d0c622ca475e8b4916463b5e36d878f1dab25a40d3896e9da71a3c767c57711e9069e5b482dd0d1223d42bc85771d8e1ae439f882f100e093c0d981a69d8f07bc0f58b448d4f30f43538b2d16222a4c7638ece9da30e4c1794ecf965a29e41a28b230db61e3c4b48c3105ba3b3c24c859901822cec17a4ecf9d7a2cb2763cb111d8e3b0c7654ecd8dca1e3a765cebd16213b260d88cc89d8f1bac75ec5b715cd1a9e61e86a7161e29b45868a870f420d145858ebd16121b6c762c73b1ae735cc3c74ebd8dce3af44c6896b0f1e3afe3728b3515b53af651387c90f8a0f8c39c8ac918863af2353cc3d0d4e2cac6a48e9f8b6e2b92353c6a7151e37ae2dd8a428d4f1a9c59a89ac8d4f1a9c6f5898d12d6344c3688e9f146e39e439d86890d6e129c2d085a502de195c4d6804b0a8e126426d4e9f8da21e3c2dd8e81868a29026f5c7c50e761bf474085b71d1127063d08ace8d4f3afc4e083e307261f244c68993113a25ac40c8deb068233243c7842b0362088435384991c7137ae1c98a75067a3a7a4e0cebf13823b0c4d649c185ba2c7c53889c10b6e0d144c68adf113a12642cc80c11bd60bd2761cb49174e310c2aa816f0cad3af60188c8b0d4632d424d8781179e0b546d087c0996b32d42b749c18f8a1ce44e08a2f159a1ddc3bc82d51b4232d475e4ebf8da23afc4c6896b1d861bac4d64ec3963e29c4760c3450f1d3afe74085b70dce1bf456f4ebd979e1f0275dc5950f82126c5e74eb9873206ec1784eb795ce3ad62dc8a5c9d6715e42bb810916893ac67378a449d5f16e452b4ead8b722952755cac306ba2a62754ca9b158a1de436486a505aa08340ee424b916a243c12583849d4f1f244fb83e314f62ec453f4e738f9239cc1f18ac69d4b06a43524ea39d362aa2750c81913253a6e4fb83f3065607c474d4e9f9af23a760d886a49d37346c7254e998df61a9274bc3f316c93a5638087929d270bcc1c38b97085a048c054814f1d23043c067883f109d3a3e1f9830e9d1b1a2439d88f513161f12745c4990e021a8a744c7a115c13a1e3d08b1c9d0b1ba43634e8389322b9a23bc49308ed3a063e287391cf21cec58f86e70d461ddc3638499093639fe2a2856e9cfb1f243e287410e4e1ca41cd8e7b87ee0fd45ad4e798f422c9273bc0cf1012210273acba9158d39ce4fb87c5153a1cec1ae8afd1ce31bbc3ca4e6f8f2e0d745244e6d87221f02735c7c50e7639a63778a8a9ccf042c5aa4e65907e208a731c7a1165139861f987a11549397e37a879294471bbc58448c39446006c00b80191185397644c89489cb722b41864e5985ba23d272bc845105d39564fb8e5391ea262a728c859030930361f18c0d1291393e727834b0682297a727ca65068a29fa726ce4d06720d1453d4e4d94be0cbc53049498726252264fcc9f1619392e171830c9c93166423885a49c8f2c342f38b009c8b151c2a884e09c870f7c1cb842a9c8329b45328b61148138fe06c83c5060536466c88a5c9c7b38f4530834f148938f619d83391481) (q (ReplayFast.packedGroup 6 0x3c1f983e31dee3cdc54f8ba915913cde1f183f31ed23cdc5304f699ebe0d0c7b3c3e307e63ac27afc5f5198625fc44e83e307e60b741ce82f301963ac277bcf5f1dee29b27afcf5f1e273c4c5864f65868a0b741ce896912ce2fcc61888b319863c0c6bc8f2f05e614740d980c50b0a207c4118807119e212c441868f021e094c1c54f5f9ebe3d8e1a28f61868629627afc5f5198625fc44e82dd073a0bcc06589c18b5a2962007c00f13821e8c5484f5d8de2310a7adc8e9168520167ac88cf0d3e0ba44024f598d0e1a1440149c1801e27043d18b0e9eaf1cec5854f5587260f8c16e889911622ef41c383850f8e1f240ac829f0a7e3d2e407891d0c7527064e08f4b1ea716bc52d4f518ae615d44014f4f835a09927a6c8a713160c3c66f87c89e971e8c0074f3187263cc27a4cad507be2aaa7a3c2f50d06300a7a2c20d09863caa7a1c097013608aa7a0c2990546089232ec65d08593cfe72b80af070d395e1878e071cae039a79ec10f1712094a79dc5af14913ce637d8aca9e6f16bc7374f359cde2a5a799c5730d1e2342798c0cb172e30d661a82f29e5f0b741cd80cd05e5270600789c11e4b1e8c7924f2d82ca1162795c01b002e0102794c2f3024a0e1a793c5170e413c9678d8b2a9e4721344428253071602a40874f218e762c8478fc6e70d493c763d68b269e3716ec52d4f198f1e1b6c3728b2116922b9277cc1bf0d021d1c77c48a3837e1b844518d789dd32274739c2f3181b03042cb49c1801e1e8c57a8a77165e270431587930b46038460686fb1631303636887971ce60b740df8c0d15a60d7455483f3061e229c49e86810dde2c82606c3e312920e4c61888c7172e296a4e0c9c1181939ce195833d1ce53a4e4c98819131622cc4c6889d05ba0f8c1c98e929ce70d0c7378aa8938329dc57a878b0f2639cc36889c11dd13c5e2dc8ae49d230a7c60846a781523a42007c6a7001e2a1c5418f078b5e290a007c6a7001e3c1c78acb0d15d63c4e2da8a509e2312f43788f0b8e961b1a783c6a7001e2bac57c85711e163c1c5834f0f8dd21a8a786c8bb13253c2e53682dd1e1622644678681161229442d98e5f15b53c2e0df8c7d05ba0bd4784c0cb14a13c1e52885b30f261c0456d400f8d4e003c782caf71c2316bc52e400f8d4e3bd4708800e9e070d1475cc2dd1d7138462d68e1090870bd42c3c7830b0e1a7a007c84315ea2c0c595862f001e1f244fb8e6187c63982007c62f0bc615c44e589fd05ba26344c5899111a223bc49285af0ba2174c082810b0212003c606cc3d1631210e4218f03181a39e65798d918b5e2962606c7c907c60dcc60685af1cde3642606c7c907c627dc5628ba91535210e4c588ef131a0b744218af3160215c42f1862f11a2174438c8e78801f11b460686830d0e200c007885911d6061433185110a5e13d2421c8431e0718bc781484390863c0e77d8ae89dfb15cc2ba87fe9df716bc5274daf8dc62e0a421cefb1dfa210c6d785af1d371e4c7378a53148a1ba474d8a549087264c40c898b11de22cc4c6889d05ba0f8c1c9833d172e0e1c6bc82f3085a0e142158bab020a042c0d981bb01320afc129888b110e210c41380cf0bca15c42e888d108da201c780c7a113e93bf677e82dd0f261e5c78085711d1a16bc52986e914a93c065768ac50dd20d745778e9b15353bf64c9881907c60e4c5cb87930df6294a77dcefb18fa06fc16e8efd0d02263444e82dd05ea3c040658a551cbe16ac5254f0195de397c77fca4d0b722b5a77ec98b11ea15c46d74efb93160b7434188f50ae2303456287930f2e0d7454d8e9b0dde2bba77bc5ad14e93bd653485af1481288e0658a4090cf0f8c1c987c9132620645cb8a408d4f1a9c4338b0f14da2c1c54381bf05ba288c58683450dc21e3c4b487a116161a0c49e4a238f2e1e4c5118ed78f422c2a511c6d1064e0b7453681bf16221a0c49e88a71316288c564835d153e27dc1f98e41861e337e3158d6a94472c441f187c70e76288a433c6a71dae219c5448a91150a337c3d08a8c99bf18bc52f8e41151e1b8466f8eed8f1e3b7e1a78a4299bf1b847348683141227644d0857d12d225bc4b3892f102a2ef43e487c507ee0fd43a0882f0102235c4498cdf001a06d434f87270e5201241628e371485337e4778edf0f0e0bac1bf8cdf100d3b7e76988f51cd715e44034e6987c60d2c6b84e418c5e1e5c3c98e6b064e263449888a91a2639a47208a7f1cfb0d7453d83f31c9607c461d8a8a9cd31e4c36886830d3e1bbc6128a8b150213246764e418c5e39ac1f189931032263468986d1064e290c0c184310436339473448679dae1a9c4338e411cfa3b7c77681bf068a0b74370878f12d230c41788967177a1f241bb8ef51dee2c0a77cc69f1686146c5ac4ef798620bd406088ef0b2e24f42f087830ba53bd60df83450dc230c417a80c111de165c49e85e10f06174c7754ef3837e1a0449e4ef18e6a017c4a64e7d9cfa3b7e58c8edb8f422c5273eceed1db61b4436b86e31cfa3a243c98ede9ddb18bc5818eeb8f422bfa76dc9c11db62cac774cb211cbe2b94772c5b914b53b6e73c8c3b1d0d27066068e9b13822cac730cad317522aa24e0ce790d0230340df82dd0f2e0c9c49e898b0f9239841ae89c09c83219c53b87a114e5219e76b86a710ce29bc5358e410da2) (ReplayFast.packedGroup 6 0x1662728c39d11462c6c57b8cc30bc216dc7bd8ae698230b747394b37815202b41c588f5053a2252003cd910b82003c0038a6d166e3dc45d7ca25136e27bc16e839d1ca22c345d7897f12f222744588bbd05e60e1c3e387c9182604940548f7502b230425d7c2dd073a330c28e8baf122a04a409983871f270bcc7c3c89d116939465758a25136e0b741ce88891ca225e44588bbd070e05643e44e5185ba0e7466185e10a3a2ebc7748915116a04a41c34b379ee20f8c56483f3153e0fdc4448ba9161924562ff880d122d226e0dd8eb904f6226c115488995d60b741ce88a3160e22244bf889d12d60bcc3c780c10dca2cdc2cc488995d60e744518b07144a26dc16e8cc30bc23ba445a869302660bcc5ea89730f1e1b947bd8ada8d27147416e839d0bfe245448c89171096017c75c82750e5a22645ea838b12e6043c3c78009001602d436d8693119d001e6c885c1001e39440038889064e37566ea8ee7868e29026eac79714e922264cf8a0505ba0e7479488890f9226344c5889d17e622cc6bc82f319860e1c1c28271033602a42fb8823104e2034435888b10a20714087872500f6094a444cf2913ae281416e839d0c6a18cc7c3897f12f222744588bbd05e60e1c1c287c701523a42003c007064e0d14773486580322442003cdd50b820b741ce8f2910b23e3c4bf8979113a22c45de8bab1af23ae41798959070e0e143e387c9036602a414f8635021e213c428883f1112033c129873b0e3e234443280071f1628a45cf8a2c9f1f0b741ce8cc30bc23e1c3e48ee913193df645388b3070d3ca616e839d1e5121662e082dd073a21644bf8979113a22c45de8bab1af23ae41798387070a1f1c3e481b301520a7c31a810f109e214441f8889019e094c38f88d110ca001c7c585bb1469216616e839d198617842fb8baf1efa3e1c3e4898d131622744598bab05e625641c3880d018202a442080cf0b7621627c3c65b198537567108f8706560cf41a18dd49f0f0b741ce8f8f15363e1c794ce0b12fe25e444e88b11e513e1e50e89af0b820b741ce8f870f9226344c5889d11522fcc459830f19860e1c0aa85f71e6d3e1e4f38a1d135e170416e8f871f232fcc7a64f8f93ce28744d785c105ba3e3c3e48a4d1f1a3e2a7c7ce9317522b127c6ce0b168237fa7c5c6330c6a0b741ce8f8712fe25e444e88b1177a0bcc1c383850f8e3e260618e909f0f18cc31a82dd073a330c2fb8baf16b2209c5a1894b1f0e1f1c4c6898b113a22cc79b83869f0f0b741ce8743053e0e1439988b5113a25625d7c2dd175d399673280ce9ca30fcc1f18e5114c229947518f7f975229d2728cd91001e394419387971efd3e163988f8395da3e0637d8bb09eff003c6c88f631ca13d9e1a28a589e470b543c04eab8e762c7a728c00307c60fcc7b38c158b7230526eace6f153530563cb8c251d55225638d82528007000c51a81858b762802001c39d05ba000c4bf889d05e603044ac8983124a25e45de896b07ea0fdc2e088590f1e16ec0c286db00b617e409589d30b6e225433185311ba922562dd862b13aa2d2452a485995e6197e58b855b8b32121624c89ac830b16ec4e9839d12fe22746bc81b305ba0bcc75c8bab130624944bc8bbd11620fd41fb81850bee196c79b8b59103e1f141c58b4311061d0412941858b760f8c1fa83f7090a2d6442c8b43030a18cc2988662890b16ec1f183f507ee0b741ce84850f8a197c2ad87410cc63c8c728465f904a2d0c4208f23019e02b405488d10e3e0e2a242c3f507ee0b741ce863316861cac791400387ea0fdc16e839d1986382c2f085f71efa305444e896b175635e475c82f312b206cc5ac8827101a030446f88410cb6197c2a085bb019e002c05688d1000612145a145418b2e2bca242c78f0b6e1b6c242889510421c643e2854113213df61ce8a35143a228c51485b71ef6286260acf7d182a3df47bf85bb13f13dfe7be898d1986382c1fa83f70bee17842dd865b135a2bcc3e28f7b0e722c5c3988b59168631947ae8b1e9efb330c2f0839d14b229344518a5313aa3dee24c85949ef335e475c8f7783662d527b6c4930b293cde16e8eb905e620340548851021d15ee004800d0af536460078d91162229e477bcef71e270d0c52e4ef78bea330c4bf889d05ba0e7417980cb14b936460078ef71b2229b47898f7105ba0e7479b87c9131a262c44e8bf305e6162c6614f3785ba0e740ac8387116a3c2644e8f0905e53c4e7898a6d0b823db47b88a25136e0b741ce8f751e6e1f1a7bac2dd073a1d1c14f8b09070a1bbc45a889d1af225647b9c1b10d4a2c1a7b6ca6d144a26dc4f785c11eda3dc61a18a509edf0b744bf8979113a23444588387070a069438f825300b206ec08780c505ed3db616e839d1d62304c79bc98d131622745f988b31e5e3ae466183870bf63cdc425881e9d630b741ce8825105621447588cc30bf617f440f8baf9d7209d45d788989d630b744bf8979113a22c479b83869b23170416e839d0bea330c4bf8979113a22c45de8387070a1f1c3e4829f0c6a18cc6c885ab0b5e3ac450289d714ce20944288f37064e1e6e383879a9d6325fc2e0839d1eda0cac19e8eb09edb0a7c44e82dd1af23ae41798f370366160c42888d111123dae38f82529ed3033417b4d918b5a364279bc2dd1e5e0bcc062810e9def)))) (q (q (ReplayFast.packedGroup 6 0x29d40078f61161a39e45868a75073a0b740018e47198625fc44e82f312b22c5c060855a8cbf003c42c8a6d068a197c4448f148cbf197c74d48898afa0d142e08baf07ee222242cc85913ab0d1c7404859801e16b442c898d113a25ac5c3878f03621a7436889d514d238e45e18a6e93ab16b4710800f10b2262c5f98cc30bce26344b580031829216675185ad1c42003c4ea862f1ebe000e2be80031e5215f4001885893ab15f41ce88a305ba1f240018f5f0bce330c4bf889d05e603047c1400f800e003c4c6889d12d627545878a6d161a0d143c786d10dc22c1c3f88ed893ab003c4ea8fb516553ef60d88f1e9f6b3ed452c4fb78bd23eda7dccb250d062c5a7dac9931032001c7da8f7f87c63c961c98b9693ab003c4c6896b1e4a16ec52083450f1e275436886db1d8629525dac5951ef611e45da8b16834f0cf4749400f801e2c3c53681a71f713b5e5ea86e512e61e3a0d3c62b0f462be431c8637161a0d1451289b713de3dfc58486db0f1e25a44b781a71dad3eee7d585969f73001c3e483e30fe22b227dbc1050ba514562e985150bb13dfe5a489ac801f3dfc0078b2b000e1f241f18fb58fe22b427d9c16b017d3c8606082f5036206fc7908b18801f001c7bf85bb0f920f8c0074fb1904a21727d7c20f0d9d3eb6104831c9f5704ec05d80da9f532cd45654f7f9efe327c5954fa785ba0e4c5cb83871f4722cc4634f7f8b763dfc52d4fa18db607c43c78b511c953dfe3178f7e9f3b1e8c5354f7f8f46293a6fec2dd1bf911b62368f149e631bac6214e9185ba0bcc1c38385018a05647484dfd873637f273ec51d16b111b673e846c9d4f06cc17a4e7d8b5e16ec5794ccd85ba0e6c66649c185ba3cc2236c9c11499003e52d87f11491001e00780071526297c543846d150a179c7bf8ea7131a262c4548e7c9d4f2a1c542862f1f4511b6003800f152628244d08a8714be17047ce846d131a262c4c988a9116639f42fb85f91d4e29ec17183f31f4a207c4258a43066e3e841874fa5873e09d41c24fa182aa1edc1c34ea79032290c75387969f3f0fdc1fa8b429d4f0c9c1ae8dd514fd39f65f9887d14fe1e5c1938e7c88db001c0078a931f3a2a1c23685f70bf2196c4fb87c91d4e29ec1fb83f507c629fc7c08a89141227644d087311f3d11b65438a4308da25fc4c288a910323e847d1c9f70f9229ec1f18ba914fd3e8631585a30f2e03841938dd514fe0d7453d8e8f85c63a3a6eac3e31ded11b650489d913421ee443e839f074229fc6ea89f70f923a9c53d83f707ea11b47cfcb5916861bbc6328a8a9bab21f453f8dd516962ea453d4f9d800e3dfe5478deb9bd62a1a7b1c6fd0d493c261c2838905d6043a5a9c6db03e22d4c3c74dd58f720e7c1d08dd49def0e5c74ac183085937e61718f4c9bab2a1c3198635141227644d08df916862d643958dd49bf31d0c6eac7ad151911b63978f811511001e007800708da375207ac0f5061d375653c8f1314f2375471a8cc312fe22745888959163639445968a5d0b723a545734dd59dee2c42236c46d064e37e46ea4ebf97e6330a6fcc46d064e1e5c7b1846c966f17d46fc446d800e003c2368a6d14d625ec1f983e314c229947bf8ea314d911b600382dd001e0e742368af9166e3afc44c8bd511622ef44c283870f9217146614ebf966e3a6c4ac8c3d160d3a6e57c82dd073a2c3475f8e9b19863e6444c88b11e113a6e4bf897912d62ef43c787c70da21b6c3728e9a9ef325a44b388b31e132ef41c385c50f913afe5868aeb0bda330c4bf897912d62ef43c787c70b621b4436d8e9b8e722b6c6218b08966f0fcc1f18a9f15922ea432fcaf9073a2c344518b070cbe2cdc5ea89730f1e1b4475f4b37873a2c344518b0715f2197c6bc81b1166e25fc4b5878f0da21b945e18ada966f0e746bc81b303620b741798eb9161a228c5838af9144a26dc4f78cc30a3a17cc413888b12963a6c59b8f791da61cca74dc9691bda1e3a59bc8b3166d197e16e839d15d617b46618f0912fd11b6003800f0cbe25ec51089eb13663ca42368a4f1f1639d63e4898b17e63e3a60ac78f0b6e1b4436d8ad91d862bf232fc3f307c6197c60a8bd5130a330c2f38e74982b197c1f183f31f3a18bc60a89591d353e761f183f31ce9197e23682dd073a3d7c2f38cc312fe2274179895901823e0c32f4f9b893216627c1c5bb0ab6294a7afcb010b76293a6f6c6d10d4911b616e839d08da25ec4d989eb14422ba42fa8cc312f222c45de83850f8e1f24609829f0c6a3ac24bdc5e70c5e330c63c87c888db0fcc1f1846d1ebe2ba454d8ac50bce330c4bf889d12b23e0a236c46d15d22bcc2f3862f198625fc4bc896b177a1e3c3e285b70da21b6c39c8ded15ad11b61fa83f705ba0e742fa8cc30b5a25fc4bc8b01138e27e451a889d119a2ef431785711af20bcc3e285d111a206cc062853908da2d12003c00714f23c4c4bd415582aa02bc0874f99873a0b747cac2f3018236446614e8391462c6c16e8e829b2317842cb497b9b22001c53c8b1105ba003c1ce897b12fe22741798959163629740608af70b3212644f4497b95ee29e47288b2d073a330c7ca889f12662bdc52e85e113d2165423c8f7b1cbe2c6c4bd8b229f2f1a0436b869e9f2b17846084e5195ee0b741ce88a3163639444bf889d1d070bcc06085b71d06) (q (ReplayFast.packedGroup 6 0x330c1ce851d18620d146fe88b311460fdc1fa8e7b0c6e3d943494feb8be217cc73d4fe9917626127f3c7ad16013f960858105019d32f619f8cbc9fc703047e14bd197a223127f0c5970b3218447efc4d108e2127a7eec6030b2d3f6e2d98ac49fb31fe45cf4fd78b7a29027eac6470c863caa7e9cadd0b622bb27e8c035007227c47e7c1bf044d271631589c50f423aee57085b115e1271630989c50142029433d49c58f42271475d4fcd9e8606fc5144fcb8b66296275dc6131d753f1657085bd14ad193e3278fc49f9300bc01989b10c261672327c0a1014a193c33f4fc78b6a294a414c57105ba031408588289f8b0284052867c9f87184c2cb4fc18f462ba27dfc22b044e0a541624f6985ba0e6c7b44fb58b6a2bb2007c2dd0c263a1c6a1800f1db53ec675087c89f4f16f452d4f9d868a0cf45684f9596922b327c9c6131ef53d564a48afa9dd71e8c7754e9b833e094a44ac6031ef5001e00388951526297c5438f551d361fdc53f8f950c5618bc5428f9d10fa3e4c4c24f9d8bc217d47798a829f2b1fdc53f83e3150e297c3e489931f2720647c68a429f1f1bbc3cc46618cc210b27c6c3491ba93e0e7c18a809f1717e47c4c3a10f713e0e2dc8a429eeb09ec1624f6f8452089c13b82c49eab22540038a910fd23a6a7a8c349030610c279cc1f11c953cde34681eb0d713c4e2ca8eb788e6148424f4e9b912a290c44a8a8f1d2b16ec5434e5187c63a5244ac003112a29e47898a791ca22c6c4ac8bd5130a330c66c87ad1c6939465888e5117aa261466185e10bea2bdc7bd8eb69ca329e41ce82dd1d36394453c4f2996b205ec15f8b429ca339445968b8703623ac44f64eb59d6a2c4277ac9250cc53ac63808bc29ca32c441a285ad1ca122560018007165e1fa444a4e9b975e2bda741c5ab15cd2ebe73a8a5c912b000c5888b2d112a16b457b4b678d1e201a44ac003162229e45968345165e001c3f88ad50726228c58d8b6712d230c444a4b678f1e16dc3688b3515cd225653c8b2d068a2b541c98e828d4f03042cd40e7814e039a32fc1b116cd003e0df8c0d05e9000e16e80070006003c4f789b7144a29b43f48b0f073a1fdc56483e3067a197c57588950f92304c3e38f750d4e2ebc4bf8979130a227445888191e5e0e1c21681591d273ec40c34baf944a0cf44f78cc30bda3d544a48b8710422c1a44ac33d073a0b744c6898b132622745f988b310323cbc6618387085a17b42fd814f1e6d197e19e83e3073a0b742be8895175e197c661897f130a3a0644e881905e610b407d8a50912b0cf41f1839d05ba3a6c3e446a7873a0b741a18e7511322f544588985070e330c0ac85ed1d6106960d288948cbf0b742f085c50b2e0e1c0608f92834f2274179400f834e3bd40d3800f0006001c740897b14d61fdc53286a70f9218ac52085a1067e3bdc32f88c70bc23afa353c7f714ca29ac2be8e93064e1e6437d8a6f0e4a1a9a78acbf3114d3a060d38003000e0f8c3fb8a648d4f1eb453941a7801e0e7400182dd000e069c740897b0fee1a9c79485f5198625e44588bbd070e1f2460987c702b23c52794ca4d0d4f0e7416e8f29068625ec56286a71d261f2278ac9d314020b744bc88b1070a0a7c1c3897f113a3c5404088251686222c4288f6f0aea3d4408781b31ed13ca62fa8e7516832d0466146a786861a9c16e8f8d12f626bc4f38f8a9d030e7416e83e30fee2b142fa8cc312fe22745248e75868632f25fdcb4105e51a9e2d78a1c834f003c1ce800305ba001c2be8e81034e18ac317863517f639d479c8f291f1e25fc4bc889d11620bcc35383869e730cf45244e7586863e3c16e83431f1a18bc1ce897f130a227440c8f151dee28544f08f8a97f70f8c56385a11492197c1a185e1198625fc44e8959170e2b2c410c1b11d31069e2be839d05ba20845fd897b0f9226344c581a7113a2fcc66185e11f1e165c19380c105ee06fc79c879897f70f8c52448118e8a12b44088c6490430d0c73a82dd06860e741f18821158e179c661897f113a0bcc4ac80c1159616e47cd8ac290430d0c1ce82dd10422fec74d87c497f70b741a18f8d0f320f8c4f08a1513521bbc79c8acd0e621d143978e7a90430f8c3c88821170e25640d886a51595208644c8bfb07c6278450a89a907ea0fdc5ea898510421eb45674f6198ce166278ac02700520bda779c5a10cbf168c2cb80b90cbd3b663c1869e9d3726344c5889d17e63e524e0c0c11b21219e19f89c0801f003c53b88670c5e3e72433c00f000e000c53b87ed10ce2992007c003000e003c3f48e219ea62bd2444cf3b1589003e16e857d001e38844fe89cb160618bc7408ad307c60e4c19e87c9131a262c4c9889d116620646bc82f31d720e141c38f7f085606cc082810b057e2222740c0030fee001a710c0030fd2001a60ac68111a12226067883b11061ffc7698252905b0f8c3e4400f800615f400385c1001e1e8c444898d1316069c4548ad314b60b741a1882d15520c3c18680e103e22c844a8cba71e2d20b61ae882d06863c5c4a88ddb16423bcc58c488994b61f2431a8c130f8e28e44fe85c105ba0d0c3fb8ad307263dfc7d388c9118e22744598ccd05e63e241c248598b722b0a007c00700060f8c007465f8b2e16547d580db08e2177c03487ad0ab7152c283400f8fee1e8c56940038cbe) (ReplayFast.packedGroup 6 0x116433486730efa16842a98c6687332bcc2de8ad6801f001c00783990fea0fcc73043998bd631b41f1839907221fd41f98fc918763fdc7438d8b159a39bc3c983430df62b2c0df8d79113e24cc7cb84790b293a1e3fa864f179e15ac33f84490f2d31b61f183f30bd631b269ac2890d4917ae3fa83e305ba30ec2f58d8b159a39bc3c9834301961bec3838acb158606fc2408cdb85ea31f65e28f968bd71fd461d83e307e60b745d489db1346283455187a30f423fec55285710d121cec74688cf11a218dc44c890f12863e7c63e8eb91e5e2d642f584e91e4e0e042eb4c6d8fea31b47fb4bfd893634fa4e2c6370f890e6630986170c0e2ddc4d88bcf158900c623c86a6801f0f8c1ee82dd000e003c01889c9146e2cac56887ef07320e445e786170ad619d433f862b08961df452c873917fa39d21ccca5901960d0c3d187a116022c942b88399162e06fc7a34399946e336c37e8fcb15c500c61cc85b514b60d141c885b5114600c452948718ad619fa018c7bf05ba0d142da83e314921fbc32788710f1e1b440188bcf0ad632e44dac44b0cfd21c63f7864f072225a44b38c31177a0bc40d886a900662f3c2b586750cfe18ac2258d3487330d141cc88a30b6a296c52982dd068a16d41f183dd10e2292244acf1f159921c63f787c10c9e15f466d86d10dfa1e3c4b48c3105e206c43548033195a3aa42388dcc87330e64402c5b514b50e661f983f507c60e6444a834505ba1a540df86e10f1e25a44b78967125e30c440a8bab05ea3f440628587100a23d4438888f0d0e1a0480648958fde193c44a8fc7068a0f8c1ee89b512d21e3c2da86d119b629224dac7ef0f8217843d0837707320e6c1f182dd186223bc5d585b5136a15c431b85d711ea271450a89e11d0e2b3a4e2c63705ba2eac3f7839907360fd41fb83dd19b61bf437389c509d21a247774cdb8fde1f040188d9f05aa11643398780936b181c5274895868a22543c785b50da2294c1f183dd00623aa452448958fde0ddc1f183dd12d223bc3e085e10c0e2254484c5710ba5225656389b51d51003e1f183f307ba001c00789c9146e2cac5798aa715a21fbc309859719b62f3c1e5856b0cfe11247fa831e801f0f8c0038345001e18ac44a8af5143e26c456287ef1d12228c57689090f7e2f3c753c56b0ce93a2657a839107360e644848aed135e279c50e87a30f422ba457886370e4e39ea484c7ef07c62b144d88a1f135e279c50e834507ee0f743d087a315e22ba43e086371b3e0b5422c86730f021b44373878f1daa2bba44ac62b068a0f8c16e8895114624247538b191e320d1416e896918620bcc060859914b612647444ea7868a1fbc3098fc90c9e19d42b6856b0b2e2f3c0608ac31dae0bca484c345112a228c7534895868a0b741c8889512123b6c0df86e10f1e25a44b78c31102a0bd47a180c11f86296c06182dd18620bd40608fdd160618dc7cf8f5912793b6e1c88ea78a2a28ec58c8ea714b5003e1a282dd000e003c51c8a1d0fde184c7368edb0f8136c64b4878e801f0d141f183f307ba001c0078db115ea287c4d88a9b158a1fbc3d08ea907922f3c6cf856b0cfe19d4224844b063a32e43be86c3056e3ba62aa87629d531fbc3e08d9f05aa1164339877d0f021ce43688d729b630d1416e80071b623b6c52d834511463aa276dc7ef0c263f243278ee90b2e263406081450f8a0bcc39c8bd512e61e3c36887790eee0a2c2b5806c9b6336c428a8a5a9b630d1445182dd1db61e3c2de86db1b621ce43e2898d113a0bcc0608fc314762c645728eeb80962e8a76dc34511460b744b48c3105e603047e18ea994762c64753c04b17463a262de8ae498df0b543be4ba38ada2e8a007c34507222254484800f12d61e3c36886e50db61b847448a1f15ae2bbc2b6804b18dd3a26744861320153a2666d900a9d0f13a473d4db18a2a2c8458c8f3115c924264e58515135d22564fe89e70a2b1fbc636400f931a1f141a283f507ee19640078a4d0a2a1e3c37286db0dc23a1c40789090b7d14561c8800f131a1f14487837707320e6c1a282dd12d230c444a8db11f3e39ec41e85150af215dc0678ea7100536c629c85d50bc2336c52d489592d230c41c8800f149a26343e2834505ba401c44a900919b63c8244aceeb14b5003e4c687c50e72243c1bb839907360e441a283e307ea0fcc1fb800f0f1e16f436886db0dc222547448e871cf6203c4aa8db09d0f1d047434e8995ea2bbc57687ef1d513a1e8058e871d12350c76d48959f82401c44a400f931a1f14487837506ee0e641cd83f507ee0b744b489671862403c0078f9f1cf6203c4aa85150f0615e42bb8803036620dc7638db18e9213a428e85d4801f26343e2890f06ee1d143a085390baa178400780c10b2e36c2007c34505ba0bd40df85bd1b62402c1a2800f1d11403e7e0900f1f82401c4b48c3107220d1416e82f5037e16f444accdb16062c6444a8ae4a01f03048044fc19f822bd2806c1fb058a0892805cb211632350c57250098b2e401e309860316054016801838496e32dc41795003833609c412950018b6a29027ffc19d038937b63c781b11bd93ff674e8b869ff72b1c7fccfef15393fde5628fef15353fd605c80da9fe7245431b8e7a9fdb22d44c68fec9fe31a2c4684fef8ff22ea27f6c3850e2e1f1a7b2c96917e6))) (q (q (ReplayFast.packedGroup 6 0x413631c87c8a09703bc1925049875e031c17c50478316116a822c4570ee6114a821c73b0f8d410615e877aa07f11ec342869ea07b15943bb503b87da2d6a0a8c15102a61f2281cc18f0cf940de15a8212a06b0d745e55033856e084a818cbf3118d40be38b8384a05b062c33b429585420a52815c1a103320bc214ac295085540a6173857511e9409e0538b54a04b17b43dc50238fd230ea810c3a305e209de13b842aa03f17d4661501d8de61b2280dc82310d6071280cc53b0d6d396e3c481f11cb5405e15c8422a02b178433c5013874e10aa7bbc1bb1eed332e19483df199540463e48c131e95403e301859aa01b03845ee500b82ea19e2485c70906d100b600a8013002216cc485870700591e6e3fb879aa0130e447fdc5e10f713fde3a0882a87f70fec1878ff382b61f2245ec0a9021900ce1fd80e5061d00b6019802d1b090ece1d9880d1179325e3f88c968047004c0088015004539061f982e3177a2d3c72089f69d233a4448a4435860a10d41834feb915a0c421d8c80d117a0ec27e5c78f119e259a7e4c3f71c053f061fc8e070f8d3ef61f4830c9b0b15b427140239b0a008a7ccc6850d0e1ffa66dc1bf19b53e0639886850d0e2d527bac7f91865120e066847d890611f45aa4f67919e25e27b2c70709c53d8e1e683cf00d93d6645687889e430a6c0cf82509dd71e141784ed782ca063a289c51300913ae634382df11e93a1e1ac831c9c5b00ec5ac8bb498db059c0784bb58a7605745a14ba3861e0a841884b7f81860b8417949c9874e0cfc44e893105f20bc406380c30f0a0b7c34f872f0e6211ec5aa49b18fee3e02273ce3f16fd0e66370878e805f006400d803e801f139c007839d176a139c1b9800f0f6a00bc1e98e2d0731139e2738a5909ce003c01789c913623c624e4c34509ce003c01789b1149a27244bf896b174527261a289c917aa25cc5d1cecd14952726661839d0bc20d1460849b186e61ed476b83d289cf001c1b9800f0f6a00bc1e987fb0c9e012c27385b5139231b46a244e7800e0dcc00787b5005e0f4c3fd864f00960d0c1ce82dd1362271c4fc8a3515e62e8c5718e8712fe25e444e8bbd199a2e1c75c82f3036206cc06080c31fba2c042cc84791e3e2c7c74d8f9f1cf6200c2bb84e709561a2c4304e9b8c6e3192743c3730f6a0f4c3fd864f00962bcc5d18e9a93630d0c0038373001e1ed401783d3136216f456b8e9b12fe22744b58b871f7a3a1a74dc7b506e6330c2f085970b2a051406d83d901720a342d185a51e3e190c63349b1800e1fec327804b174626c4636cc6d000d00be017800f073a3a6c5da8e2d873a0b742da8e7517aa26146618e2d0bda3f9a74dc02f1d3629647758f198b62292a775c3e314923b5c0074edb83623d8a76bc0070ff6193c4ce804b18d93a6e017800f07c6001c2da89c9146e2b440258c6d1a8b16cc57148a3893a1aaa44ac34511451a4e3a586c8805f003c1ce83e307ee001c32c802f1f3a28544f08ad1158a26a44518acb1a8a2b0c76686e512d2259c5f98c3111662ef46618b871d7237f43498feb1eb206c47b288111129351637e84991ef61784661897f0d5622740d88b8698db1fec327856d0dfa138c24b87770f021ce416a806d031a19fc33e85e10c563514661402f801e0e740178399176b294c7b388a314b10e6600387fb0c9e003c1ce83e307ea0d0c0258bb5073231b41a1839d05ba227c44c8bd5102a22c44c289731986147476b89c7146a2b8c58b8047037e1c943718731044e08ac7ba888d111e220c5ac81291d360e2a76bc39d11463b3456e4c6d8686256458b89bd8b7a2b721ccc56d073226f42f0897f19852ed657988a315d926f61a1889d12d6256458b878f0da21b6c27084bd16250e662b683430ff619d43158399113e22645ea8933177a25cc3e287390eee1b44378878f176a2c7a1ccc3430bd500be003800f005e29341cc8a4b1ece2964766896911372fcc6188f988bd70b741ce8e7287331fec3278eea805f001c3fd864f001e0d0c0258399005e00cc4e489b10b3a2e8c2f089bd17ea330a1ccc0070ff6193c025800f0bd62f544c28cc30bc231b41cc80070ff6193c025800f0bd62f544c28cc30bc231b44b98899177a0d0c34a82dd0cb20dcc79088cf1e32011c2cb85951f56124c24d8ed71db61b443c7889b138e27e451a8b010be63d6276dc04717aa26146618899177a0d0c34a86a5125216f44e389f9146a2c042f98f590e5a226c5928edb0dba2c7a76dcc8b0a0a3b6a7acc51d104e3fcc4a587c50e261cca78cce8717fa3c7c37389290d46124c2cb8fab1e313c860078bd5130a330c2f0897311322ef41a180070b2e16547d5849309363c8436886e70f1e3a1c58f89c713f228d4023889b1dae2c042e18c651fd53b5e31e8ed71e8f159433a4f219f56003c1ce8bd5130a330c2f0897311322ef4458834305ba001c1b986a512523c642de8f2118d715946354f218bc23b5c2828b010b86171c3e2838b0e721c5c3918b249e331ed47438c8b1dae14143d98edb8e961c8a76bc63d1dab1eb4754cd7b0bbd3a262d2855118cd3a1e5718adf1cc31b6c3c74c6d8ff6193c2b686fd09c219fc3c087770d4a154c0c582cf05aa00640ee45eb800e1fec3278343001e0e741ee82dd170e0bcc0d880c11ec60e6478f85970b321854308806d05aa) (ReplayFast.packedGroup 6 0x33aa030c061147e282c51d881b0fba0252507c42d08660a5c1614a0b80c235ba503c01d0352366249dc021094518a616d8310812b025451b41e3881632c2051c0a10b72289a04ac0a10b76289a030c061014502163a387c70542265a032c72f16b5018e1888c29044d018604a8085143e018c50b869503c618a403080650b2e1654619849f1187007c06d41e380c61fdc50b409580c6285c043c7f7184902160508d21144d020e6a387c680c7025403180a30142289c0428083010e280c2dc8a1b1a4a28bc39d893b146628ec3d787ad0e0e284c461879907c625ec68240a584f60a0421940a3946e027e0508d3680c7025405286d10d2a018c04f80a3146e282c51786d7140e0d7c6738ba103c5282e0518a3719f6349450386e31435028e36886e10da61b7c5038a2f167e286a04fc6d10146027c5058a370dc21b4c5038a2f06ae32da505c6d118c1265e34086b8814b02941f18a0f142502964cb8a37014a28bc340809514061f1c4c689931a26206435c81e71416283e3d28d3b1475282e0508a27084e1f0c0428083142610847bf8e871415029604a80a5140e33ec51b89978f8e26344b58d310f1d02963e3898d12d6193c51b80a514761bbc6b2465f8352077a052c7c7131a25ac32780a5146d193e1a58398812b283c3278a070662025432f89cf145e265c51b839912ce2ef468449cf87d21a0436b81f11b4a1ae24cbc095014b02940518d288cbf0254507864f140e0cc432f898d12d60e6451b893b8fd235b232fc0a1144e33cc04aca0f0c9e281c19883e90142289c21387c3014a028c0428083010e28ec3928a330cbe1dec3be86d10ffa1bbc3838a2f14361a040f8893b0e8a1d1c04a898d19121eb4461409587d2273c04a89971152344c7de83130d760b9417384ab100e280c072882e92771bbc6818a2e8cbf1ce43a587c7145e263434086d703e224ea327c0a50146193c39c865f146e1c243bd4ba18146027c12381a90489197e0508a27141e193c39c83350cbe259c5de83e9139e02544cb8ba1145e1d143a38d0914761cbc7028c73105619741d483ab103d34260508cf3144d32263178c72990311d42624ba1814a028c644465f8f1e1b4c36f8a2f1eba286a327ca0f014a027c3278a37066a197c4c6896b0f1e1b4436986df1a9628ba32fcc81141d193e50783e90f8e1c2450783e9131a193c5e48a0a8c9f22a444e86290146027c19482db20ae193c0f38a1f0482197c2cb4b778bea21f2327c8a9113a028c04f832905b6415c0f382410362347c50140a18c9e358c32780a11a62357a050cd09143e356c50d8b770142029433b90a1147e3dec515862b0c9e1fec50b8d59094e167c25e8a2f174230843c781e712ce2ef463987c9141e0f741924d598c9e1fec50b8d09143e356c50d8b770142029433b90a1147e3dec5159091147618ac04f84e10da21c2c5038e691ab134ee3928d3aa15b04bc216509581ee10b26adcd5b212942ae1d390a985b60bca5bbcd09143e180c5bb50a7875642962fe87b8a1470cd418950a1814a028431486450ced427e3748794a13b032c17c509b86b636ca84cc1d3060d425e3a387c69a13342484aca370fea193a849c3a9085542463f7864e967b1bb459e508f860a02e46cc508d84f610aa11bc325046e0c7a845c17708594226479809ca10f02e42d25085a06210b2681cda51a05206e05280a30e4a206a176c80905d9420e34f878505e92fe61ff835500ce420409d813f071e114c3d782a717f20c02840c355060541fe1cb8a94a0fb2a545608d77157540de1909037063d41ee0a38cad1f47007c06e492b87be0b8c4958fa3070941e6180907787760ef403650758dee2f22835c365009539ae47689909c3b15dc735491b8bbe1ec40af8139023500f62b686f1097a387401e907712360f5483a907920d6191c33b81610b4d41e63aa86430aad41d63ab86cd05521dea48dca0f0de212f483a9077174e2d240b7864320d632cc48d80b90b2d41de01e8a0f0de212f42b68e1d20ea14a46538615174e2d24036816f0cce190c83582c9194900f650786f1097a15b483a84e11e62322c365875720d6191c2d380eb0096080401e507580421b1c2d086cb0eae3f52839c931113a3bac34f50718ada19d2837c6f320db0814364506b941e006400b801b123541a65a48ba702de03c2833c7f120cb0b5c3c0465d8cba196c3dc465d930a206432e50638f8e304c0a88299168541862b687fb0cfd417e4cd8a01104d417602f894d0e65416e34d8eeaa0b3035c06c811ca0af0b6c194830c89cf051406d40118022139a7b1c0111ec53f560088fd4805f00440174f4580223d12795c0111e5531560088c548117004404540898022022201fc011007d010600880409b3700446cd40438022010a4aec01112b936860088da09b3f00446cf4d99802236625e7c011179d01b6008806c9b9314842824265850a09926d1c13f08b126e63cf87a5084926760a18190920b0cbc16d8da30f1d0c8e0f78f410d7106f60de81b516a900b60dc82df05e9008e1ad8322802b03bc18f401386be3722008c01500260044011802d122216d44ce402d8046241401689b8920b16bc4ce402d804600540098011005a241282ac70917192d065a08b86a0a715b43bd4c478de6311a828c7eb0f2504de0be80c9026d413e1d585f30f71)) (q (ReplayFast.packedGroup 6 0x1a424e919989a2168278dcf1b161d460e8c18aeca32f19342ef51959afe464e34f8725151a06fc5394e4d9c9a1e3a8c8c441087a1df28c7cb25162e1c945954eab9d562c928c6cb150e762c4a8c5cb2d22eb45d457b518999b22cba8c3c54b0b4135fe6bf8b150d122c4a8c2c2d1051d460e2fa8b06a3030d0416d8b52a2ff2b148bec5b5149145ee292849ca2f32c842f68afc87b301a403583d8a2ef06fc19e822697771b4c4cb8bbb0f1d45d62d68b10a2e716b431e8b1087df0fbc1f88b42a2e307bc8b7c73f0d7121c63fd887085970b2c8b6c40708b545ae16b86f3048945a63be8777054e0a0c37f82d8a2cf319c2d0516581d616a28b1c1d90dda1a928a9c6ed0d91399e0828e66a23f12f488f495d9c762aa23ebc6550ca61f5c3e9915312b945860238048a2a7083c19291530b3e082a8afc183074e283a8aec2030649456e2cc896301b5456657a8de59bca2bb23ead15122a6105c3ea91350d9d455e2cf8324a03b1d4c80e51558982010a3b0c0ef0ec1454e8a88325219a1d848a6803e9e3316d478c51518832412a8a7c3a70859451e2618409080e451a8a6c4c10d9d426e103835b0de634dc84d49899692151c4c4514b84ee0b0411551498812287c1aa84071a960c828a3c019226945163aa87571a95450e2b591419ec61f0289fc725159544f64358822a2771c9458951398ea61f943ec513786ae36ca89ac4c10986005c02151338282063a648c357192144c62d484c312b944be3ac8a1a878b0f140c85107872e3bdc88388c6a25b051c06e512b86ae34ea894c06d224f126c2ca4d999b32037403381dea24b1c9457051238e4a295a890c72514ed447e37c86cca23b436c2cb47618ebe1d846a5511b83b61aa2437c751059a1dea14dc199053609c44374ff78e863fda88cc6f320cd445e2f685d6a22b1dcc1475027878a0f0c0364e7d874e0a5421582f12042086c437c1f910de071235ac3e90d6a1a2c813427b874e23244bf898d202610b465f827b20c604bc73e5015874e23244bf842d197e05d480a511386be012a888c70d221f0d7c3cc510da21a292419a8a44a21b0d3419d8a96a217295c1a68ace9daf19fc76b8674a2131c1c5f55027874e0ca416d87c7131a262c4c9889d11522fcc40c830d061e32fc81082f3205604cc28e902697030d8c5c04d678e76359c672510797e62ee2882c1cb0601440e4a48681180544060e986a8a1ff17cc5ad50fd84c600623b8c6770ee219e287dc5650ced43e61dc83b700d928de3758a3687830f041df806ca1ef13a45ad50f586de0c02846c3ff0639254e3e38c1312a509f6140908c84ef09f413b50f3a1e629bc36d8b12a1e71b4c3708a70a0d72c643708a7680c30184835507980c241e2008c06100213d8e0308f629fab01847ea402f80c200ba7a2c0611e8931560308c548033018400c401780c2005a00dc061003536860308da09b3f01846cf4cab80c232aa5e7c061179d012e030804a809b01840264b7b80c22dea036c06100d90ec614083b0a1e3070414082f0a1df0184307860b00d943b63cf87a3160943ae19f8b7e90cb018400d8864a1d31e1418850e7953e07c458450e58fea309283bc06120ed438e146814907ad34de03083210d9634dc36450e18b46437e05c80f0988b31147cb50dd856e084286dc0610c22185403650d98f96435e68a8996a1ab16bc52350d383e21b7435d50d18a9611d428250cf8dee1b225ccc6f9173143360768324a19707347174d5b82ce356a864c13f031d431e37386c8a18b190c861c4b90b41430639d8a8ca17f0cec53d50bd8ff63712437c86f10d142ee441881e917b175c2e88159117936de3788db6a17301846378d9ea16f01843bc877705aa15ac6cf8bcf0f8142d60758088a1670b8c47a8f4ca163262c5a550af87e60b8c18a50a1800e29f2848c66d0ef941be1018cb09fd702cc0864f4f8402090a795c20f0d913bbe47a8ec793161f32734c551143d38de63c882c9adf1cec4e74d6d977a23343e487c50ba20a9429c8952994f0184383856d0f3619d41b3804b1eca13842388ca69acb1c945464d6394fa0b8c53d4cdd865233726afcab7037e298a4b6c96d14c1356e05e811a9ab329fc53d8a4314fa354e19983df1ded352e0308017005d2cde59b8aeb0bda2be269dc203063934de0b68b7a89bf11e426f4a1b856e286a699c0ef0b4534c62d78a449437018450d4d298b5e2952007c2ef001d000e17780028c47018409d806c8c3f187c0348622801f086400741bd805206f2001c7c30005349601c8ec69a4326fc7774d098dca38da676c68919d932063ab906e976b00ec5da451388c6144a0d2c275034931de1578f4e98db152c64042658356099261fc0bd18d928de63b895d80c2005c00d801912b928ae0b78324944f29d41038b1e943f018461f4a1b80323caa051c2e3062102861aa840b0639027e1f98e4a80c3028c50d806114560284513809f146e354c6908a1e9a0b00740e98d989a070e9c501c3291a65028e0518a0299f71f846194cf385e20be417080ce99cf030c17a4cb78e562d6a614c01d01b52e866cc908f003a40da59fc0cb065a0bca51fc3e916fa31ca51dc63318c928ce0ec8361060128be1f4905684f309f413c8224942f3fac49f4a138356077a030c0611405282e0ef8306903707fc18e409587be) (ReplayFast.packedGroup 6 0x29fa7d0cabf15522c845958fa114ed47ce55b887d15953ce6454896b0f1e2af453a8b1f1e722a9a8dad1b523e3176c04551dd88421ff46c1c2b91b0546d604585291fbe1682212c091084946c616a8d2e81171eb40455191a0ee0c1a843c3350f1d022e3d8808a9cfb34548214d4da05639f221dd0870b2d00461aa80110601046e8218ab905ba0e747f6408b82361bec045420b964e2aa45908d7714ed022e3d491dd0236082c1ee8d4d011618ac36886ff0dce18f48d880071b0229f2045c20b02361ea48ee8d4d0f5246d48ee842501220ae4045811b0d4210ec18091910c7a13526a6d1b5084a02446bd82b50572177c6a686fd22cd41f655c907d14c535363678d4d22a9477604591b50416477420391b8a3bb46d4045820b080e47c48cc91dd23e547d62908473093947762d191dd0b4147ce6a58c670b5147c68da91350b4147be813830681171e8c04551ed9c9e1e3a8f5cabd151e0b741c3408b82361bec3d4808b236a108415582b9012218f426a87fd0ef947a684783208117022c8dac08f1af646d2045c7a9041610840488d7b0bbe353404551e785ba0e4c1c3408b8842022c8f2c4710b41478e0038ac0975b2eb44d351d9959e410c566411b8f62046a8e0c73b0f99046e3d1811aa36f357c53e4ed5a36e177a08dc7a91daa046c8ec84250c7a4702860d0c1151547861aa895682371ea408d820b23b23b5421282b5057247842cb91e309a2122c2d280b90115478e0488c6721be16928f0c6f30b2e1b3c238804301ae282a8ecd1d91daa082c20391b91daa101c8efc5a30b42352c8eec0ed097e010a8ecced50f5210848e082ab0572024431e91d4a3af2b3c39d8acca3ab18ac26a877d0ffa1c1c38491db239f473c3928eaf95c23abc58551cf956e2b2c58d8a6f160e294c8e4d1dd1059470e89d8b1c9dab023c76a51c1812235ec2ef811b011a46de8ba859696672c9c39d8b2089ab1354292856e96630784147411b8f62046a2eec5dd154e0ca456845dd96622cca1ead1890f9226344b5878f231d046e8db811b0bba168208dc11b07aa177c1058171237319348cec01b002e366a8bac0bb2339282e8c48007235e29f23c8c7a30f52462208dc11b0f460ae43d482ab2382082c38387090efa12943fb87f50f2201ac8dd81df0602257e0038ab121aa2ad208dc7a3236e0ad415c86cf0f520aac04691c107ba1b443be918f0236257c20391c7237218ac50587c9131a25ac8de91c922ea1c2c75d51bd95ea16b458751758e4a470a505c7a922e9257e36884790f521e8c1ea87fd237a1c2c4af8a0aa37b463c72791890f1e25a44b3892f18622ef43e3918d232a2afc5488ad3129229da4afc4a1094a007c4af411b8f52046c8dc91bd0839470626a8525094946f621d87a9236e0ad415c86cf1afe1e8c15583dd08f21b448c791bd0e160d8425283010a4a06c48e391c12387470c57651bd9afe0f7423c86d10e1e13548c883010362473c8e091cca37346dc2d0443b85560ae4813843b0a4a1df208dc2b505721e8c3d482ab011a0f541058407237201a4035852523761df43fe811b141718f42ef411b8236356c05d8901141546e63d187a907aa128c252801f09aa1df43fe91b9123619da8dcc7a90f4646e28ddc06900d60f5a8dbc4d108e21282105c7b1041546ce56583a71511465e0e7828e8417465c76a80190562287c10586a1035d46c68de87c9177e472276ac17102d23b52105c7ad23661c1c8db808d056a0ac40d7801d232e35ec8d8820b0f5211e48dd51bf8b7629728ddc6d107ba1e8c8c781b10c5635fc31e91bb0f92263449891bea3770f748dd8b1aa36346c42ef51b38416465c6bd87a9011a008400e8479093e01a4292811b0bbe46cc8ea82ab05720f748eb862b0c7a1c240d887a30da21df43fb91db23b22adc5898acb162a2c1c5378a53208647767508f8ca3b72b94772cee5161d47666bf91baa3af1e8c8c451d5836218ac3d18d7f05560ae41ee86d10e1e1df40e5918f0c7a1ff420391d70f922634498869f156e2a8458c91d51511082e15c91d909a2082a8ecd1971af60234010801d093e01a408d85df0c7a1bbc4d651d78f46365c5968aab165e2a4c8eac39d120946de3d891b6a3a709840d751d1a21a1e3a8e7cb1b16522cb434191c0a39b29bc5898b151542410c8e5cd151aed46de8cb91b70d4246cc3d68d7aa393001c7268abca38b2ac42da8a46a37b29e45968a93068a29e45918b2d16a62aaa8dbd197236e1354268802109460f548da8069003a046c2ef87a9003246f400e91c4a38f1fec3be51c581e216928e1c5ad160d4706315869f125a2ef43e49173a2e62bda8dec2b90556101c8de51bba3761a7a8dfc69f12ed46f63d18707237146ee3d1892d177a1f248c451b98efa18f43fe51b78042128424e86a10a4246ce8d991b582e205a42ef51b38032287c15881aea353106420b8018a32f465c26891a8a36346742cb51af80062afc8d6cab723571c9455d51a98c9a16828d3d1a101b2073c036519d8276046a8cbc08f0f6202443d48425084246748cb86a1093646843268fbb230e177a8d2c007157d465e04787b10042007424f80690a42046c8cb4c6985ba31a28ced19d0a9615342d051a38d121ae2873d0e714d946763d8864d23394686813919f86aa0c028cec08f2337008400e85df0236))))) (q (q (q (ReplayFast.packedGroup 6 0x37ea505c62b0da21a84246849309221b9c37f863d2332282c93c898b17e6383455e8b2b15e62b445bb8b0c9c1b49e44c6896b23da38343c783271741282e5058abd164a2c7c53a80071ace46849184a0b9c1a46840038ec48c7f485455b43d58c561b4431f904507aa1bc43858b7306aa39e21ead0450da24af43799189064e282c1ea463f8ff618fc22c82cf00354af6368870f05ae114c193835b07aa462293cd2790f894aee54181bf14d14ae655383e915a14ade5658c7315414ad62d685b115b54ace3928eba9acb359454852b1837e29d2957c72523054ab62a385550ef94aae5678c7315494aa66b28a88a54f0b643be52a594e21cec53952178eb61f9490b52a395ee4a862da8a5ca53f2a941f48acea53b393c6b9529b8c5635ca90cd21914ed4a6656683e9154500be3d8802ea39b2a8456583e9239938ee71d83e9252f2b2c3928acea52b17d4578528f965629dc5908ad30e764a3a949cb1714de2b2c8c6928ea5232c94567864f14e5474e8e98018a51f0d2c6b9528595ea46be2d88ae4894348948e6402f805e1bbc01784a1250a0044383920f1d6e01a429491af0b2e487432684c50876036a8d7c707241e14a40348eb70b2e035c90e86510c9a13142d280f106b246ba946cd15131a264c689881920fa46ec3929286a517083c18e47918f5a1e42944c93d1315128601792850e0e1282943caa107e64732942c6fb005d4a0e5578ab5250316e45234d1d87e634745a545438bbe19d42a18d7aa4af2c4c5388acd12922a2a63ec1bf18fa252278acd8f1e2a21f25e3cbc7129149365778ed5a49a2c82017ced5005e1bf492b4e379c6e21f2939c5a1094e33b2934c87d18f2350292bccad2337180c4d64d8f83e2363a8b9c7b923ee29f465f8aac9e7347dc92b8a7c9dab1e8c01787ad24d21bf476a8f389a2b082c68a92289e73466c01786ff0dce1bf43d687a90da245cc79c9271957a2c9453a8b1f154e1cec910cd771a2a2d2a79cd17323ea127403492731c1a18ac90e4e0d9c1a2ae45518a71248e0fcc19c8f389c1b2d4c6b390e70b5a38325a9cabb14e62d4c5525173893a01a4596917324e1466e3d487ad005e1bf437386ff00221a849348ed5233547ee5848ab524422b228ddcabb164e2c2c5678a731f1a295a8cdc6d1093a466c315863d0c9a13148dd800723c62af4762cabb14c62ae453e83451d8946ee0348ba106aa46ec2d280ed23f5466e24e806923ea466c2ef8d5b0b520c942628091042549fe39d8ced19ca1f1401d82a10a7605747a5527d955e0f8c561527b95de16b458452798f9249de90f873b24d549d62d291878b4615442624ed5935a18f476a91871af549ce31e921ca4e347d490e40bd817a00fa937c00715693d267a48ac0a4db2afc55a85f5156149ae55c83e3159949a63d6808f1af619442ef81670b45499e1f48aaca4cb19b422c4b5385c60ce45a95263807e0104011526195260d0456a525f86ae0c0292ec32f16e1496e0ab810ea4b30e2c1c3829d04a5495e1d38aaca4ab1d343ec4da3828a368a0e1d13d038549469288a9aa4a70b8c5534b7196e21e3a928c3df1589493e1b78956a49b17d4584524b865e0d1c5225249956e2d2c5505247957227dc551524583fa06ba921c1c9035d49060ea8300a47f18f42d0523d8a9e35ea017c7ad005d48ee55683e915293ce679c898ca473062c8304b73800e2af455b8a63236e29f455c834516e548de1ce838aa46b1694919c0b91b352d4e1f98b5296e71e3c5b98f969ac736046b1523183e22a9a8c5d18b063d48be1f98a9aa33345cc596402f8f46466431e802ea4571d5c16791c6a35f193432885a512c2462e6a58fad1b35282e1aa8a0a805f1ea48cc862b00221b444d684d10de21c2c0178e79a312463c91584a39c7a1e3a017c5db0c56128c24a85970f22193432885a501da00bc01f8fad04120c9c8c78d7f08f246bc4bb878f12d2259c4978bbd0d3e1f140d890c1035e036412b806c894711e4251918b0c56193432885a501da00bc01f8fad245e39e4586522f864e01a46bf91af0f1e25dc4b48967125e2ef434f87c5036243048fd8355237548ae4b38bbd245248ac3e443d587aa48ac916cabf07e62aa2915ce3b07e646b2914cabf16422c9c55492278e762d2a912cab707c62b2a911cabf07c62b4a910c73b1a81487e55d83e3159d46668cc8eb7093e01a4294921d8bbe486e6ad85a2a43306fc5485217859e1df27d0cabf165629dc5548ad306720f7c7d0521587be2b2a6c9d1f30f721c946c95213957e2c3c5698a911e4a296a908cd59150d00463d88010a41f1bec383849e85630ac4155828ea41b2bc42da8a56a4172a841978a88a413410c39587431a41481e0b68d4a80231eb40085205957a330c547520386722d4a5d7ca79175e2a4a900c5b9149947fe7828b10a3e318240364011a3e2479400851dd95e2477457b51fd8e721b3a8fdc0dd060d47e653d90c1169547768218aeea36b13142d04425811e1092045c357060900463d4808b23f2164c8da84990c061a841ee86ff0dce1bec8fd8011086a1072008c3dd0c0612648fd8529002247728fdc00715762ae455e8a63158229f4557873b068a1f1c5df8ecca3bb180c30684990b421314047854523b947e60459199195910fe21f84410cf905a60b68169017e02228fbc39d072e) (q (ReplayFast.packedGroup 6 0xc2c6bf87250e7628a44f88a6f15120d143c78d7312de259c5b48bbd19da45c42c7d0430a76057400788be89471fec2b6863d18de47c433a44618e8a3be208dd13b1c9a25bc5b48d7f0e761c945378d171541041e05b8d7f0da2170494691ed12d225bc497894116d2041c51c8b2116322c9c9118ad3251e2ccc6728ced24320dcc1f587290a762ed434f8727110a23a42308f2109e62de2083c6d1016e47b44b48c3117e624bc7278d7f020e046c58a8acf151a29cc77f9193074e06fc2f084790d4e0be208dc6d1016e47b44b78b6922761cec6768dcd2539041e36880b71c9e47b44b4892f17e630c408d896f16d244ec67281e7020e4a341ee83710639046e6bf8b15159e2a345398af11dfe464c1d381bf0b1e0be2083d1ed12de2da494691cd253e1c9410540b7816e1bfc53c87a3165e2cb42e08d1900221b440838a9322364b0405b8b2d0dfa4b1a083c34525ae1e3a05bc7b102362af43d187ad00221b4437f86fd14ea128c8078cb706aa446c05b8e3f21de4b6c0368c5503a640dc4888d5b09fa11dc2cf85de816f1b4400887ad0f46046c3d88abd0dfe1bf4251900f14ea32dc1aa8ae3163e2c9439d8689165628d44fc89c715e6246c58685f50c7626344c589931a262fcc79b917123ca468c3dc8f8b095612b40f38391073e1cac411832106062d6440f880701c203045a18efd05d6041c05b463b8e761a243e287c70c660f74748893917e6250431d87b89237046c3d180110da21eb43d88abd0dfe1bf4251900f14ea32dc88d87fb257e47c41aa863d1a0a19ec81b818d01da01b448884fd123532de5718b1f0f5a2c9439d86890f622af43d18b2b146a27e44e38ad1072e0f8c6a0898d132621ec689881922e247942568a59008e0d248a5842d02ee05f465b51d78e562d62807ca75163e2c9439d8b2b151e001c1ce82dd001e1f1c4c6889d201d128e2518b2aa337466c2ca4e019e32380208dc01123ae1bfc37e920902354afe3fd83550ad61dd42b2902722921152904d11b241148c68a4831ea4134afc2ca8b770c7a1fec95f86790cea06342b5806c9d230c740f3862b16c61af208dc7a30f621eb436885c1023628e47488b20a3af4b7400886d10dfe1bf435481db25821eb497091d70f461ec43d692e525ce49dc4b4896712e62fcc5de881923ba304c9188b2114e22c741cb90a706961cb4904842ca5cf2ae439d8abaa5c34b8497392e9958a16c456152e79a8226344b592e58f1e4b8e1a5834d14814b863d887ad15722aec5568a63155e0d2c76692df9ae625bc3158b6924e54b7637f87a30f621eb4368928d0236488a96dc0d70b354b1e9638ae6a5b32ac46a08ac4a5af25a459dcc31167549fe171920296772cec5c3500f94b20d0c73a82f315e603048075271873a0b741c252278b7a295276fc3451dbd3c9e2de8a429ddb16f45234b538b7a297248ec17d16b518ee1cf83a106ea3c9c73d44a3a4e2128c2e0896f12ce25ac5b48bbd20fa489c31d8b1d15460b8c1f98fed12ce2ef455182e3244e0ce45a7896911660fcc7d283a11dd918ee5a98d770e761a24676904313b6283454c87c522e212b41fb880f123a16dc31d522794e229cc9138a609ddb28b44f989bf163a2a8c39582e307f62d2c7fb881e9d232c9c53b8a91234a0d1432c8e910f1d046e2e0811b141229f45468a8b14be001c32c8eed1d2325bc4b38b69177a49fa08dc11b13aa1e3a08dc5c112d225bc4b3896b17e630c44598b69177a4b5c0038cc30cb2147408d8e91140a49fc5394e91873a0b740078f03068a410c3e387c918262eac6fe8a3113ea3a4296bc96f16d22ae45318abb068a1cec96acced25a735cc6e6c4a71b99046e5388b1d001e046a95cd2b916594b465728ad70bea2b6a967c75b059e0aea966c8a920ad4b2e3ac877ca5931d643ec52c78b622bda962c41308220062961c1f11aee0b6c5b58fbca58343bc2ca444f8cea113c33b4865802e219295fd0ef16ee47c630291f087ab10041ea52bd83b6464295acadf0b6e2c22955c82b111a0b1294ac0112527180c2ca483783660b7c0f58836a52329b45858d77153d3a0e57b8e8316214a3672791ed12ce25ac5de9214a4ff49fc8215231a0863aea90ad1d90f8e430490a9043145a27cc4df827b1641485651889f5138609ec5935181964229dc5958ad315524604548520982a248228f2cb1f19da2c92250c4a11635475656883a7151d473e6c58f48a37b1d9c33e5199965a2af49348ad0a08b19cc22c4f5394d207c454d4eff951a32fc5674ec59c622c1a73cceff15d500be5578a6715be2a646c78ac2802300bc23880110b4138c63928b0a9c1b2bd468acf53161d1dce8928adc8ecb4a5458540118f4600421eac2cf08b100461ea8011005e00843d6863d0f62345437787090e0e1bec31586d10f5238347188c371d0e1d943b9821301224752718d1cf234938368c4928d13f5345637787090df61b443fb87a923122ea46198d15000e46b26fdcadd15da16cc5294b738f8a1cec95543d5805e0f548f24a0b85ae0d6c22947918e4a488a1eac7a30f5a1ea43d8862b005e1b44505863d1bf6122c378870b07aa1e448c79279252626344b591bd0e4a4a421eac6d108f21ea43d68a0b0de21c2c5b9848900420044813865107aa38348f0813f1c6138363158e789bf718f44d64b77a56a) (ReplayFast.packedGroup 6 0x2fb296ec6dd14dd4a1e3d184a0a4ef2b2c55b8a8916362bb45838a5307c6219a939c32b06862912924cabf15ea2cbc5878a5b15a62a449118866a1df004488d90eea42b492458d519584263a1a89dcae515ea16cc52d5125a466255a80ac28905160c1a66cc8a51b1d32be68d83128a8706a402044a18f5a4c3437d913b261a12843fb87a90da2150c55f8b2f164e2ccc5698d41131a344c93945438942004498687f50fee1ea437d87090da2150c2ca85e119b216842538d9312fe2614689881919da46ea250d30d0df644ec25087a9261a1c243689015157e2c9c59785a30b421e5c07084a7064e33b449f88ad1d1e32bc55450158da24c3438386fb0e121ea425090151afe168425387251576001c61b8d0725ba2b8280acb1b156e4a1c657cc37000d150e98686fb0f521c1c8c49159230625e45de8caf0a862b8493e9042995f2c5491290428a871c942d58b0a89434a5498686fb22764c3437d85430f5235fc38487070da212842d08c37094e46243cb832722b2405455f8ae5163229dc5698a9105ba0e4c65750159afe485480a91952249405658a8acb151248946768d13202948564968931177a24dc90a92770d6d128698686fb0f5235fc38487070da2168425384a1157e2b9453b8ad326122aa2250c4a1224a12846bf872525bb2aec5398aa526122b3a2a1d30d0df644ec9868ba9261a1bec2a187a90e121c1c3688f750b4230bc3cb8d63094e0384193931d26522cbc5938af514ee2aa496e8a90a653358c98e8de5265246545338ae115ce2a6496e8a80a63b35fc58d8aa1156e29bc98e83f31ae946562409194a65324b449a8937169e2f5483e89dd1d1e25b2993c4c502da4c9600f80f08a87180c2cb8f750b2a3eac2a1522fa45e2ac2991c443238d4c868608a92a63f2b8439d8ae6a63b463458d531b95e21cec57b513b963a44ec590531985120a3422c5317916a0e1a432c40d081e219298acac514fe347c5245313963a2b3c5528d8f14e53cf6215842d0526053c79e4b899712043a988ca890d022a2a987c1d524bd4c363d4800aa60b4c1458f530b8eb610343ec53099b1e2dac8694ed595de3b548f8530795623d4c7258a9a816f0eec05b53059b1e2a9a981c2e311e94c063ad8d4aa5ff0d144ac47658eca2c9a20dc08f01221d6420d87d8a307364c8c187250ec94bf65378acb1b1e2a8297dc18d0cf5306e0878c1b05854be658c8b8315e94b465c39210a59f103496751e595ca4b448f252f7959221f455a4cef99de410a97aca7d068e291a979c2af035a085a049c0930e454bc65668341151540268048b08a5df3f1c57652ed827e050418152eb948e292443e8a5aa5cb02b40674ce199c232fa88ac4a71899002e3d1800a816f09740e791148017002c59780b70f5a3362970c3f70f993cb60b88f2ca5bb0b6c34081bf065635dc4218938a5b70b744675091859e1d448484e5b85c6396a96bc3c90f814b1e87c840108b1210e4978c31108623d206ec01d01b94b061b081d504794a4e1ee83e307e62b449498aa680171e8c005526386b6206c4b09262a57f0e4c1a0842aa5672ad416e8a86a53b28947a55293979e0d6c64b528f8f8a1cec52b519b825e283a7e9c1b924b1284e3988a129bcf0b5c1b087fb204e1152005c0b70016379a7d3cfa715c9002e7e9800b00221c2c8cd5285a05607da7e9c0b700161c2c7e987ad00161c2c9599284a51b1fec5ec52098b622a0a8f8cab910fa2b328f2caaf10fa2b0a184c147061105ee479817a80171e8c00580b71bcf2c5c59587ad1bcd465e0a88662a327062c33e518b92fe09ec083c3eb020d44861aa831ca15b265c852c1e70639424e209841110c905ee5a1809d02f6198a81dc25f232d403e3d78ab8a01316ec52a4e4d9c9a2b2277ccab51d2316ec5234e4d8b76292265bc099013610c25dac5690a55284e7c58e7a91e323c404e48f791ee1cd214bcf410f8e0a5c15082249237402433d491186aa12e425a914912c2462a474c6330c6a2d0c5ac88c18bf20eac3dc485783de1d1c4cb479192e620644b48bf3075642b43dc46a7807600e435d463b8b6a290a005c7ad001513ce160909287fb0ebc852400b801648340088a57252616ec585415f850a284a083d0a72075002e05b800b16261c943d18b208017041c05b870f0da2057c00587a32241002e6bf84c700161e8c1a7872514b5002e3d1800a86fb1e94508400b8f1e259c5de904312de2da46768969125e314c39d8bbb03d607c40f78d7305de002c213858f02ba14ec4a081f103de00e4040882f118223841fe863b06fa23d2005c5c10b1e057429d894100722ed441788e10c7623d42798727001518ee29d846788d212c21bec2eb06fa34942338b788b1f1c9451c44f386e61e42005c8e9110a002a0afc0b714de1cec6bf86d102be1e3c4b78b690c75057e1a78a528273057c09c818e89471fbc83841078f46041a005c857001613cc39087291e41046e7908720820f02dc3688107084e046c4fe8a3916422c645938a7716662a441a2878f1ae62eec4b7896703de07c45b48bbd0b1e33b208dc107084e02dc6bf870f0da2046c58a8b1d151a29cc0df83450f1e25bc5b48815064625a45f9872f0e62270c5188427098e18ec39c84a31616382c413882311262074162822b0b76009231dcd731b9a1ada08dd13b0236))) (q (q (ReplayFast.packedGroup 6 0x257e3d889d10c56257c3d191e5249a2fb268acb2f25f2346c4fd4bed97da1c1c74189fb131a262c4548bf3005e345476a8b209a2b27ec4c688a9265616ac9178ac514d22a6c198930697db3cbc3cc8327265e34545f68cd999b22b025f6cf2f064e4cbc68a89fb131a22a45f6932b956a4d145644bed97da435297ccabf26922b4a926cc5712bd47964af87a30f622744315835918ae1eb49958d7f174206c43cc86d10e0e479493c91889e5f2b345388a55249a0d2479751e5931a262c4988bf323064be48f2532b86b226624afc7b113a218ac4af87a323fe492499589fb1316264c5f9881922e617d49ba495f8f6231744af537fa6ee49ba9bec7810eee0ab416c537b961229b436e92909cfb2c845698a7715ca2ccc5938aa90dba345c1f48e7ca55f4abc9bb85b314a14abe9bb8ada9a9703bc6a547658f724abc3b2537994ae1c945294b7396e64a643e45377a4022b5c2d78a4aa40316ac900532b95d626dc4f78a2515922c3c54f8a51150e0fa416d932aa4cf0c3c747926690cf2b047a48af710ce2c429bad22f158a29345418f2515614dce5628a4d06662a6a9acc70306ca4d6293bc183072649da940d281155d371e1af8dc69b870d7c6e151b98c9a194400c91b89a77104469d53719cfa33b29b7cb1d139e29ca9b6c3290662297a669c32919a54dae0eb86aaa6d311c4351536788b611540a0819097f72fec3dc48e987d238146398b4311d22d644c281810756232a9b1cb2f16664d8a9b2c2e7100d4d8e5908ad316322cbc53b89cf15514d860ed86a4a6bf0d7c6ef535d8df61a8a9aac2db06524d54998c2db07d20ca4998535b86623ef272ac2e31ca94d660ec8c83048e090c1548216a6af0d946ef53558d6a3ef264ac7f50e0e15b464a5353959632f45295351931620b273bc32914060bcc0dc8e76a69f0e4c16e8cbd129229029a6c7e918794d2e37d8beaa68f0af43c05343892e01b299bc3e123cd118636b8460a6570e9c99551b98ca246e2961c6590005445e2b8911697f30ef45fc515f867e457a35ac0390d69418e04d9062988b1b5c622400f8f86003a94ec9ef25394aae04d92aaa5830cf496150b98ff642e2653c7f7194d424636980848cdf19bc84848578dae215a4c4c4b9131145c63449170a16f1fec85b4cdd85b63372168c2d1258120de3468836a46f0b7491b42cb86b60b2a7a2c20f1e89473e1b991cea617109c99b52d78fe24b5a83dc7e5261541be203906e8bbb0bbc2ee4c9b86aa326a6e4c59320f511ce2398dc8a653026404d8432885f0b0c2175287815249624e8c7a313a13c361f18d411e1a479a93bc3e319dd219e52e8a9310ce2b52914c7811c5615ba8fbc2f325b622624e8d287171a4a1c4e88e118fee1e4a6c5cb6b1aed274693b932923ee0d644e892870fba1eb46c58abf15a62cbc9148d1b2695362e94389d124ee4ca43d687dd0b4603848fb836506b20c9c6c58e1124ed362e9978d8b155a2b0455d8a9514c60fa40f88caf2085362e66c8d8b26862c2c9a38d1b23f54d0e2fa90312685362e6c58a9723b24cce68d8e8ea06321f48188dd4a65f4ccc5754cd995aa2c4452e8f49155629e466c8ef6a3ef4a1c3c987dd0f5a492493b8e110b4603848fb835f23fe42840018ab1269a2ad28fbcd6323fe4cbc9a68ab523ee29429a6c5f50b5e4d0c523532f956226bc50e89e7158a2a0c54d922f265d4d2e5908bdb26932aa46c78a76a68f2c245ed9345953e363c53653439492295c39d926899a3093c66853418a521a8a99fc73b12b6262c3e3533d8b5e2ad299cc3e326714cde99a8333148547de8fb89b713de28945648a87266e2c4299dc7df0f254cbe1718329265d4ce61cb82dd265527464e887f526514cde1f1932aa66b0ca41968a489aa7261440c8d52a65b2b14928932d15354c762d78a5293a327449438bea9f1b0b8c7ac8d8e9e2b0b8c54b8ef714892fb6193835906ca3c547c649d197da49dc70889d1161e26dc4f78a2515d62ad45888ac907c60e5c98e8a8725664cac528531d86b20d943d68d6e9c230c9c9268f2e93a349dc5f689d1157e2bd458c8b2f15a6488c7088a9110ce296a708c681157e0d641b28aa914ee1b5c6c781f111562da45b186ba93a349dc5f69335263a38442fa9173130a206419385a301c2274453f8a7d1baa290a99ac32706b20d949998f1515822adc5568a9514c6273c3d692e69e2b17d499a8ad515563c5453c53358bea3cec43e897f130a22a440c8dd5148a363c52053339f1a2ac2998c8d104f54cbe13d88a919b94cae19f80cb034f069c13d531d8f5a456293bd2870f312fb65f69277064e0d9c1ae931d161e2c1c55a8b11150e29b454f90e712b20fcc5f48e4aa4ef1fdc9954bed8fee2fb25c4ca791d1e29824e8c5c1265e43549978327000e0d7c93b868117122cbc56a8aab1e922742997d32f15614b4656185b314913cbe55c8b2116462c24566926b14aa47c48188ef69713362c5c48a5b15a6219c5484b899b16358c8b991f712fe25e44c2889d11a22ef445888190aea410c7e487c7070a0e1c6ac92d10e8e400c7978b88a65f2bd457b8a4d158a2a0c8b990311efd3e3657a8af724a229a45268ac5260e22947c6532d86663bda6b7cb07162229b45648b0b1ade2a7a995d2870f394ca69438792a63b4c7400390d4a63b001c5584beda50e) (ReplayFast.packedGroup 6 0x1ce47ae9443a55e2baaa1fd2f70e4a48ee3d78b0aa39f4e543bc507f952e41fc5544f499e92473c91d543595f62c0c3928afea77715ac9be5369953a0fa45634017802e074c78f40178dde005c9dd93691d094eeea1a8016a2cb2b4c2f68ac49f67473c7254ca5a72a329200bc6ef0082322c7d991650a9e005c50d84bd272a4eeaa17ca9f152e2aac5548a4520622a529ddc77b0ef21fd465a51658dde322c9ab9361173a023407582d922ca2fbc79893ba9f671bbc02086c90d961d5c89a80eb17de1bbc7d98f8ea2cb03ac3628211285e4592a1ac6ef0d461d5c5ed84710d963184108542f82e23012718c74b1c613ece78f8c8b03a60bf40208fb30a9e005c25e8757272a4eea7d9c0eb1f66168a9cfc6450ce94ade7448c67011e437a61ac2db1869078e10181e2a2bf1ee428b812707613b4663983e9273e26325f4cd631da218ac2d180e122be45cc2f085971de603045f4943724272a7c3178a9c97d350bc5f4943ea2bf25fca1a89849da33b4406085970bc231e2724cb2f161e296c5548a9115a62afca1b8f7e81b7036c5abc5970b3214a424f801f08e23924078816f0b41036e5ab862b0b42168c05c915b01b611c4034849e96af1e641b38327284651145ab8b2f161e296c5548a9115a6060c1f4921308592d5ea23889d12fe22645de94230f320c9c1b3944513da1e641b3821928564adca21873118e632fc4d18a0d148a2a7c39785f916ae457aa23c79906ce511c5248ac90f320d9c42c5447a8461e6419380c12856484ca2382f2a8572a04a158a42a88b030446488c5113a2ef4855944514fe31cc53d5445a88a511e16d943ca88b0304464889d05e6484ca21ca4928832b0c2dc8ac8a4270e9c8ed50ab95aa2a4c55590ab165d3b466b19213119250dc44e8a7b152e3b4454a521393f6263444e943f2446484aa1fcd6324220bcc1d3839d155950f654c943b948a50e62dc8a9ea86f23145de88c9115227ec66f9266a84b16942d0816f2849035606a8d9aa86b22a440c942e986b0e4c61a8ccaa86350c454f542f9ac650baa19c16f21bd36ae6d5923b0f8d50bea179267286329ec5228a971efe2a52a17ca8715922a7c1f48cd2a85b16e456f5241a48201b2a15c5b9150d50a6a0f94291d133a242d15429a84a509e047816f22cd509686f80f10b2e007c30d849ea8471c24a10c7e90f25507e2cc915b0172007c93a541d83b601b2a0dc2071731506625584ad1689505e8df8b10a82b2cdc5818b0f0bc62bd2a09ceb905be1ccca08c69111e9069e1d381a68f2b1bdc3ca44df894e137aa07c6f71a6d50362a58506923b10ac21682bf1239502e6f1806ca81310245bd5407896e123426e540588720c0a168c2d100d9339e1a382e119cd500e4118e1d122950062a485550cf94ffe24c896299bb15c45824c2f90ce388c4e8486786be0d9c617836510cd30be9ff8b0490cf2a4c55582db15aa297457b87b115820e4c65e8899169e33740708c2f10cd4ffe5e4835f15560d9c193879315260b6c57b8a5d01962b547828b110fd62cbc1d385ed17f531e64fd8c7922e54ff621382ef22e54fee454827a80171ea400593f9802216544e853f7894e079c35f448189022bca9fad33506194fce1998a589d272f6c5044123829e048c749490d8e561cb4411401b8036005c00c890ca7e329941a78a48a7df1c6c1c24c7f98fe0c329f6c89d1405354e6a9887ca7d71b9c363501d840240729f4c10f03360e2a92ac7e524a94f9e0d68210a7cb043c1c54285850a099a8a9c20722a54f8e55d83df154918fe31f8aa089032b8c2408b16a7c32bbc5628a9b15da1b4c84353df9d922a2a9eec6a527b7075c03653d98bea45ca9ebcb090db22b6a9ead3b315be4f4e36f8b12a7a30e4c44a53ada75a2ad29e7d2db12cd4e9e37c93a68113022407585a2a79b267422c53cba1e61e3a9e4c2d3051d4f1e267877a83fb0b2438581fd039208fa7e6ca091f9a28125b0cab5148e2d8455653c596323e5c53b53c39632313c59050bfa49642fc5214bcd979a1e3a9e0cb270d062c629dfc2a704c9496e92d838aa77b1e1c1c353bb996a1dea9dcd3b30db21b6c5ed8a66a76f0a9c3bd53b5a7562a429d9c6d30db22b729d8cd7b0b294ebe0e886a4a75b2a7c6c68ac8a7572afc8f38ad2a7531b7c3708a66a74f081436653a58fba39c2598c26b16614e8e19e8a40a6ff0e9c9bf4db39ac625fc4c2889d103236cc90853a1861e22948a7506da4ae2ae26d9c3a705e11d763ae906c9a6f081c1af8d371b6536666cc8956a73f22a4669539d996600626a3cd470f894e6e56983e915514e665488a2f15a54e5e2a885550d8d4e5615682a90d914e4e15782b30d914e462a78a1f16f61b22021c7570ef1010602080430d954e3e59f8a50a71b130c2d0538b95120b6c550538995ee2b9c2d98a5c8a9f1b2c50d86c68a97153c2a586c6a6931b242a986caa63f4c7c56f49d1a69218f43d889d0a70f159433e52dd99422b7496e8b12a70b0aa43bc52c785161e02163c2c7258d4e0e44c8a02967f0b6c59f538182a210b29bfc2db06522fea9bac1db060d4d263d49348a6cf0b3c3bc534992be021c3d8895f1bee341c9bf534581960bda997c2cf080e4d9a926d31b15dd47963fb8c3c9e5f270c4fa8a3116b53b564dd89f114522d6a741c3671bbd2fb616682030489)) (q (ReplayFast.packedGroup 6 0x1b7c3728acb14ca4be47fe8a7ea6bb337c747515b898a319c00f915a828715b4322934f273e19f40468142a6a71bf49b0937ca69f15b43d5864508364d262d1867d02c20062108c1a9042132663788c98a5f31b4436f8bdb1595399656686d915aa2a5c3c78967177a2d3c73291d90f921ebc3158aad1ad63a3a732cacd15aa3d243d78e65159d4b7e2de8a489ccb1b6439d8ef696d735dc5b58338805b06e4004802d05e204c4732529d9c9a2b4259ed1530082081c59e8b7b02da0c8290ec6550ca600628cec037007218a44ed42a58f8a0a943e44b8b8e0a2cd23f5c7eb0f261c1c8a58a9b0c263f0c3cb82fb85f62e2a8a5ca990b662912891ca7306be2a9288ac4190031440e177839305e2440c9a792ba9eab2b1c7aa8a6aa2074d4c57641938326052a86ec36317951af61ac830287670bd4178813105020eca19cc33903e2027a29dcc650e8a14ec35e50d58f0a0b7c17088071a4a20bc3a386b8a19b145c2eb5069868209ea141c28304813cfe39c872298030b5c3f286f318013c763f987c09da30b5c3858db89cfb0b5c3fd8c2c9c931f1c75090129c230b748814d15919e25e465f4cd387d20ca416d81a6988315b426d4019803246724a8c56d0de213821d1ce0d074631043778f8f12a238442cb43a398ae0e8c5698a5b15520ccc59783e91522392437d879906d23cfc68a88a919a6038437d935d166a3a2268acb2115520fa44c6904309cb1ebc59343a387462c8479f8e2287472c643408aa915222b4c1948b0f14b639241b98d1503e607d43d882db06522cbc1f48a3913fa272c5818d9919123d3447a8ed116fa23bc0588e1d01ca0e8c1d2884f105e208c08685e509ca175268acad315522c3c59783e9273222a44c68c8920863c745814c419642310468a8b21165e2c9c34486fb166a39f268acb0f0f5e34543d68d9898832c8458c93630f5e3102691c5990a52165a620ca770dae2aa40f88d1525f218ac45585a116d244524a8cb0f0f32296c2f08b2f15a62aa479f895100960da46548599002e14a424f8b491a4618ac2ac8c411a213cfe3778a5b155237dc1b28ad315222e345f58b0f165e3c5c5d38b4901c218ac768495195521bbc7088365152237dc569832714b62e345f58b0f165e39243d88d991da203844a84e4995522a4416d8e489c233cfc06b8e109e7f296c5c78f3f161d38467088368a0471494294867a9bc318446f04043a72a010a78ac59f02de153a279cf8f06b213ca742ce8521ba1b2a77bd2df0f1d385e3c3834705e5010659e84c1040e1bb49a49153219a01046d390cb1a9537e633a867d0287050c0c74d3d8aa61382273c6131f86139c3e04bf78ff2385a4f4cbf70f1d056e2cb859909361892030cb8f0dde056c0308beb162101866c48d3d00c218ac0ad8b4913d101860ad8f8f00c2222400b86ef173a34f46c48ad51636060c6fc892117e621f43928ac10f5e2ca26fcc6630b7215646918ae69a7b056c6c48a5c8877019c312415b9f1e0d941ac87b50f86056c6fc8061171e348c5a484bd174e41a42b1816f1a7a10ea6fccf8f06ca0d641938889171e005c3778b9d1bf21ec477b89b713de28945648b07153e29b45288adb15f20fa4a1f80470dc625fc4bc898510f622a45de8819229631cc609862b0c72168c070831303da1cbc5a1891d07562d6277bc0171bf21ebc71ace212246388439285b915c1388652985b915b937e67c78359064e22245c780170dde2e746fc85c11c423bdc71a92809def222400b86ef173a1eb46c94e358f863d244c28bf310323c5471a8f4d148938d63e18f491dee3d3454b4e21960e2ad494e8a509bf31f0c7c783590dde2e747a4832711122e3c71092f7156a2a7c5f98df89c4338845248a4f148e38c63178e369c4316e45619031155d3666597862f160531066208c7291131bbc630888899af38d45974bc992ae02e46cc48898dde2f242f0888919ae38847188a5b0b2e035c79fd0691e2d3c165de8c889c6317844448e210bce1bbc5ce8cd7002e32a42cb859501ae03646cd906919663adc24f8c8b00d614949ce82d90ef61d2ca1a87b10ca24872710c6ef173a2e3c66b8017160e2c3c65485970b2a035c6cd90691966127c035852505b238c43bd4cd78dde2e7466b87e917160f3417d8f6326fa14942cd4b8b8fd21f02444cb8f09e61ea43cf941489e7408c0adc4f302b6388478286ef173a22245c79415002e2e2c5298a4f0c5e38dc3928a471aa71ebc52b4b8b802e1bbc2d78aed0e4a2bc478584bd26ed056e27986ef173a2e3c00b87b117161eb40ad897f25d6364c996415b9c424eb486a815b15aa2aac6a98a5c82b74eb44548f3b1e9225f41cb887d285e40c465d897905c63a3c4e98a01177a22c471b815b18263cfa9d6cac5149a2bdc9b9903115612e2e3778b9d0f6213cc5c7801724da4eb42fa8b8b158a231c1cb8bf30ecb1eb43b253ad9c4213ca996c5af15e92e2e2fa932d149913ce3778b9d171e005c4db89ef144a2b245888a6d14a22a7c5758b07161e0ccc1f494450b821ec455a82e3072e4a742fd8b8b116a23244c6838709e627ec609815912392e2e54f8a5115920ccc57588a9275a079c5c592aea53b2a7c1718ac9066650fc71b926912fe14fc45480331c0e4a72a22c6ef173a2e3c5648a9f07d22c3c00b8b07282a50fc4bc8bbd0f8e) (ReplayFast.packedGroup 6 0x1e1c3c1800724f229f455b8d5f251127b6a1087070f3e27b2953d15b1fbe02442a9854500d64a9a6bac7e928421c1c377934d0da21c243d294910f4650a43d0879f1e921e5c1939425094e0bec6ba8aa315564dc45524d759aea3ab656f8ead161135d67a487870f06525c533931f1ae90bee30982fb1f85525e7a487870f064a449768b65292b4dc45395291915622a45b4898d21a627749488a6b19122992a12c5a10b4a50940b79493a1be1662a48d4210e0e1bbc9a68d07285148be9178af6a91f35fc47a548d95ba2a045578a671586384456f548b95da2ac45348aef15063844562514ba2962a6aa44cad9149e16cc5745487950a15c45414e5da5b63972a42c08f011a1d8a7edcfdb1491520e56383e31565520653186e3155d02fe05f8d9a81d3103c22c403f81d200fa66eccdd15ed47061f991c0a70b0adc9c2547f8dea12f45a4855526b951f650889df01014cbe046932e9b6b1bf46da547b88160c74a3d86490fb244e43ac8a1b0426062c0d4845b23422e843b786110cf551ee83d916d28f319b490b5477859e103422d547597e623bc3dc85d30722040c1c7444d8ef611343bb547394e61c945374ee79dce297a8b6c2cf22d93d466cf946a9d430f8c6788ea11ea151c61c694690bad51be47689469cd739ac2e951879cd61742896c28905b102e6896801f0172461c91a546d8f424c6a8a1c7ef1b3e450c9be4737929a1cda069c0d31b3551ae1e38f1ca2f7133c8bd46498c9251aa9adca6915363d4c9ad546b8c960062a34c8ed11713aa67548594a8cf16f457354659056223450754638e0e1e629dfc7770ef2159423993bf0e45518633f81650ce9150e010801d0a861b0c352545f8e9e1d4400c545d82c605841924f5985c63d64725545b82e20062957cc25255d42761d3909ca8b30d6c6245457811e024421054559b820132a29cefb15f1514609e806ca89f44a42cb8f6d01a94bb65918ad5155629e46c78ac0a32b0d6481b808d02da46520c8d2ed032151363a383f50f8d4bee3fd92faa8971eb486887229d9f1a2c7675243881e103400c4283887244ca0e4c1c90506490aa24c4b7285f122c26c5199a3322caa816c64720594e6626093638b42190c9aec5a51e2a16829a7ce0117fa1b9c9b0806d1a864b7c4d65129a1b644a297cc6a50d46076c24d806ca5bf036430a85969c03351470085a10b4a05bc378929da72e153a700c4bd1a8b380452c8d4515e549063178aeaa3b32c6c583862f15f545162018018a27f297419d8aaaa073452489b4fcb86c238fc81392409ca71d2c035877b0a3e1ebc72987229f531bcc6e24e65a1f2100c22c4e5398ee1a4a714c2070de61a4a686caf30bda2c0267ec7570eaa00625f1cb2b1a8e2cb232ac6530caa12f49d380188f9f4e7c5ee86450c2a03bc81c41ed8b2a165c24a80d900d903ae3e7910d152e07b456987a10f4a1e7c5678aad1e922b5417180eb15862f8c7ae84bd0de21ce471440eb952e07b456987a5155a0b8c3cf8ad51e921e8456787cf01d62f8e56691d90d12394a075ca9703da2b4c3d28aad0f3e2b54886878b01d61ce43ab8755169600644c688a91d1e03845f7929c81d707b4569879f15aa1e94556910d152e33f47668a6519021bcc64586c90d8e00640f382011f66455445480eb131a2f8c4fd4cfd952e07b456987a5155a1e7c56a910d12ce2ef45a7935d13f507b68868a97142a27846868acf0f4e1ebc56a8aad1e920b8c67e8ac31cca4be4356874b1f66079c8638acb0d921b7c379878f14ca259c0f68bbd07f6254a67ecd0d159e33f47888acc99fb2a5c6868acf0f5e2ab417187cf221a33f456586810da63f2a7cad2df15853bde33c816121bd34363928acb25be2b0c67ecd4922fd1f3e88687cf155a1e943d88ac70f562b543d78acf15a633f45618e651dee322c68685a31f2a1b945328c810032191ca1f4f95a21a1e0c3e78aad0f562b543d78acf0f4a2b4c3d88ac719fa2b0c7328ef71a1a168c3158787152e28544f089a90f1e35cc4b389730e721d043a18bbd169e1b241fd81e7105e38743928acb0e2e3c7c0d888389def1b9c89f4d0da21a1f3c55687b1158e1eac56a87af159e33f45618e65152e28544f089a919163c542d08d0d0dbe1b945658a65190200640759155039a3c7a686c0e10f0e1e3c4b38bbd169e0fec5d1831103ce1b2439c91451ae603ac31b9155105e065c70e4cfd8ae22b1467e8acd1f2a2e9c378936299fb1cec7d48ef68f9f1e1c8868a9706e64e6456a87a90f3e1e9c5638ad30ae22b1467e8ac3285e2b343e78fa90f1e25a44b38bf3169e4d3c5648bdd1a1a511a7d4c6d10da63ea29a7c5e71a92364a3e7d39915aa33f4561875b0f9e4d3c726542f8ea63d7267ed39915aa50bc1ee8cfd159a1d4ca1f94478fc6511632287d899fb50bc1ee939915aa1e0c88686d90f1e25bc5b4943f0fc619142d08cfd0fb150fe2db8ac8a85f4e6456a879f15a64be43d48ac70f4e2b3c3c3910d152e28544f089a91c960c3ca1780e1159a2f7436c81f3159238742f389e90742243297cd10d114e22b4618897325f21e3aa17d39915aa1d4c3d38acf0f3e2b4c8868a971c96079c863913ea733443454b93991c82259a9d6d35d13ed4e66886878f0da24b7c561917d158a2cd456586d3159a3e545d3936399163c5297cc6d1221a)))) (q (q (ReplayFast.packedGroup 6 0x8fc382804ca69b05d433b5335a7362cba995c19514f54c6e563857115894c5630a944ea6170f7c88352a792fa29245328337152d4a460e981aea4ef2bd45748ab1149a2b148838aeaa2f345e4577496192c2206c6cd52579906034c1815245839a4912924c6450b41484616d868106561b5c771453b8dae07c443c88a71272262c11283fb10ae14ec9554fcf83e20cac36b8fce842b06a410a51a9a8ea262a8c1c10916b53ca634081f106621ee44bf89851a2620643988d17189a10b4215853d03023ca28aad3fb20ad120e24182f896ab174c2e8812508c62d52867cd1b16c93d5e1e783029d5301ec03e87489c470b6c0df88cf2705316662c82f09c2b09ec1d38e149b6713049ae49c1997e27046694c4392c245542cf8da693db05c49c8479d8dea0912363cb090bb73d5c58844b79bae3734676441d94a20cb454f423593da291453d833f152d065653f83e915250466121879d28fe090c711835f06ce1bdc6218db3046a006436486c7040208c425b8d9b0232065430186411d5106569e38d9b02321ea42ca859912c648cc0ca87b10bb610740b9423589761b3411a8f3b8ac613826d9cc43040a447a621c2430f3b388c1af90750dee1ea406d863d0c063bca122d47f1885090e6fb89d10f3a090c5a4911f0ca233f2121c7a90f6227448d4940f1e921bdc3d1804d048a0af41218327171a49248c18985103248448098f3a848b01343ce87a90f6246a44e8940f1ac61bdc3d1824504820c9c0d88b8d2492460c4bf8db3113a4c523cec7a90f6227448d4940f1e92358c37b87a3219d090e3d487b113a246a4a078f491ac61bdc3d1879d0486433e0f38b8d23fe49248c1897f130a22a440c943127ea48423cec9d10dee08b4867876d0f3946a683a89d0985f1ea4617499d88ba11540b1899ca1ef130436343d1828a0a3417f83d0a1bb0fcc4bd507d874e2a0a81ac5b315013f6e7ed8a492746290a7edcfdb06860cfc5324fdb94fe0d2452f4f3ba5a22b12750c4c50a8a023c6fc490b8f26242c3cb4e11958a362e79d8ac898bf46a42618cf697971f845d44bc7a6ee510a4f6d30b266a29fa3f5d35906ca51523f4c2011731139e5698ac527b22b2217dc4ef21ed086e3f482fb17520bec3f48c370fd20bec3cf87eb28421c1c3778709269a1e9410d8aef14aa2b3455c925715162c8c618941f118e3a247bf80ed09ce2c2210dc7a50fd20bec3cf87eb13da1e8ca1087070dde1c24368934d29161e5ca0f832708f23a2407687a1254e16842738bc70c562b845e58d7f04352f2e5638a851c222aca5e3cb1515122adc5298acb160e49dc58d421b84362b860038a6284372b848db81bf148629fc5498a8d150e359c10d8ea095c32b8456a8a93178e2b02570c00725ce317c34f481385ba234a17dcae128421bbc3f488130fd62bbc52a870715be1e5c17d85b916112b8640987a528421c1c368934d17961e7c3d090dd1e922b845558aa526e2129ca124ae190264374a1086ef0f3e1e843d287070e121b447ed802f14ce2b9c6c58ae09fb75084377934d0fd2204c5e587a11afe1e7c3d287a30e0e1c2436894910f2e50947a4832705f6129c94892ed265652540f890d31c962da45568ab3131e32225e5c7a50fd627b4a108709269a2bb45348a9b149a2ac47a98681066e3d643cf922e90271e943f594210e0e1bbc9a6881328522bba409cd6317961fac4f694210e0e1c2436886811fb62b5c5348a4d15064aec7a98343008e204a7edd4210e0e1bbc9a6942897971faca1087070dde4d34a148aec8fd727b4a1087070dde1c24368934d0afa1fac3cf8fdb206a1e943d08d63291e229c49c907d2712396c5e583270afa452c1f98b651a3f347c5335035a1ba1faa7edd0350fd5396e7ed8ade9a5f185c5e74bc5859e34ba3f5c79f28421c2438387eb14ce2b0c525834915ce1bbc56f934d15ba1a044f687e90f4a2abc93e948d186e396c54c47eb978a1fa461b8bc526361e944f694210dde1c243f48f4926b651b43f58797064e16cc52a8a411cb6291aa36c57d0fd24aba9adc6811fb54c6e3d289ed28421bbc384934d26361fa461b531b96262adc55092fd05c6229c3d0948e978b15f4a108707269a37eca1086ef178a3f6a881c5b3149d3f6e2d98a54978b50843848bc51a3f16cc5204bc593da15f47ed8bc519bb16cc5214bc58b6638443d28a4693db2f142b894210e0e1e8c4f69488978b2f14a1086ef0f4627b4a4c934d25121e7c38486d119ba2b1488181b125760d8c1e3830099bb2a6c6ba8cdd0f0e1e0c9ad88ab16d2347a881c9ed28421c2437787a329322f147a98a9b0e0e525c6ba879f0f061b446af8337008e089c43b89371a3f51b468b4bc58f4627b43f48bc5186e521a5e2c7a313da357ca108707292e4d3494487091aea1e1c3c186d1068606fc8818b83178a347a881d4210e121e8c4f68d751abe0d0c81a86ef29324d34944879f19ba1e1c36889af143a279c5748ac50aee1e94558910307c61e8444f889915e24c6c5b488b10e521c9c79b8e6723cd49069208ae8a9332bf42b88aeea92f2b642b88ad6a5132bec2b88aec9aeb29ac2b88a689abf29342b88a4e93db1fa46ba8ba90fd235d4a1087070dde30dca0f8e8901da139c6ba87e9269a508438486ef0e0e30dca0f87a50f2e4a9c2d0862b0f420c9c3cf86d113da) (q (ReplayFast.packedGroup 6 0x206c07780df003212fc2478c0e9c6b1de47158762848738d45f582429c6b1c1c71a424384860bbc32c800684871ed41b98709295646246fb9297271650d4121910fa21e2fa2a55d4ab1bee4a5aa55c7b50f5250d49c5d38b067e4de29c5ce350bce0e7416e837317f64e2c6f280cb26f14e2e3da910922222fa48c452898fba001a7b2c3591f1d285e50b86ef17e1285e3da8d7f26f2285c6f289d1286a4a242f68f752552032ca55938b119e23ec2c88dfb08f237dc2b6804b1ec952aea558a179eea1ed4a5691891bee51cc9fe8fef12ba2c4c3fb8b15271607c43c990e5283e1b447448d7701c2285aa56cfef1702442499d86450b42507c95b8fdf0c22165aa55c35d0f3637ea832c6d120ca43caa54d1092311529e56587b512ba28a44dd89f11c764552a52c0070bc54d9e16a90daa07b1fec67e903d26cd527e3fd87b5293e1e4c8c7549fa93e12f4a51c773294316f49bc5139881e44e2a4fd49b0b41527667e90f701bd526e3fd86430c8e4d9e67e93670031525e2609495898603bc9ce80dea92316cc6f2541185ca5042a47c6670b2d5226a438b150e623cbaa43c72d0e4a3b52a40c7250e6228c45ad8b1ca8db101c2048018a7fb51b4a39937906924a5c9fe895d28da4de4a39834f1afa463aa36d3fd12ba29dc52d834306920d3c5488ad3231e1fdc61b53fda7fa29dc19b8a5aa7fb51cc19b9378a62b1fec813845708aa063416a806ca50319243ec526d876a2fe41aa83ff18920c740b3838f055e06b4142883482cf49b40b393d8a4db02f40b3801e99831f9c6604d93a18e364a074c18b01d1497690b864898570b4c61550198a52127a632cc650e8a406291fca7d0bc62af454a8d6324b946ae19782db07f53c8e3a28bb69de70fa48344cdf8c720fb43e44c798ff641925b0c3a720492d5679190da8bc7291c5aa8b8f156a178c2d78ab08bc72d545c785e31a864a0a2f1d23f155a3bcc53e85e316aa2d8437b91ab157e49b499d940f15822a5463c8cdf1aad49b691f8ef323562afc79c8b6114fa291c55685e3156a4ff44c28819172e4a0488891091e9146aea118b6196c246ac5594b619de646dc5318a7d156e291c91f8aad067e2d544d38a1113be4c545ea881904362afc9368f39209225fc4bc82f10f0e2d8472f8aaf290227225b0c8cd148e3bcc53e923f155a0cfc2f18b550d5a269c50889df0fea1f745b08ab515820afc1608b970c5e0fb42e882fb1ad94c564c2821b24db48fc5568ef314fa178c65f8abea47f34ac5aa4eb183623ac28dcd2f903b6074c98a43e787ce05dc2184ef396aa086c0308abe91133d1419245e38bc62e3c5aa45e39de62a5455a821b157e179c55987a91582178c5588b55111229f437785e1134e28444ef87930b2e1fdc0608cd315593bce55a821b157e179c5598b5511121bbc2f18ab10bc23bcc32891b919fa3caa2f1c57d247e19642f1948924d948fe5aa8ab528da1bd491f533d95761eb4559523fa0a22afc2f68ab3097a48fa5aacb551562291c99e90e5290d523637d8b8ca917037c7444b5596aa3a2ca43d4870fea4a0aa43cc3d16a943fe5be87c696ab2adc5aa879f21fe2afa8b9ce890b3143fe39287a7157530ce23c941e96ab086c55f8ab915822adc4d38a1113be46ac5598c331afa2ab45aa87f521ca30dc0098aaf25ba29f48db8a471fb62724398897f131a09ec3978cbf1d360fb41f590fe96ab2d5462e8a6296ab2afc55a8ac10c5e2adc36b873116aa0d64a31928296ab086455f8ab50bce2ab455b8a1113be29f48db8f3922e60cf462c897f12f21cbc3c382e105be227483988cd16aa0be2619cab704362afc560948715722fa453186d718652fa610d8c571bee1c2411a8b8d17d130ce54a91ab1566521c55c8ac1156e07c4619862b0c5e16842d18ab5094e03843fa8c4d0f2e24e449f8327242222b453e83131eea3d22619cab9152a07c4a438ac1156e30cc07085a5094e313449c8b692422263c53e8d0713f530ce55c8ab715822a540f8948b0e0e2abc10c948d0fee30cc3cb8a471ac646dc193804700c5523655c8a9503e22b045568f4913f60cc4657548b8f321e4c19387f71e92522c62684a70b42169431580e1195e27eaa45c93f16d222b44c7831319be27ea8d5cab704362afc3d691aaa9131e8c5595487948e2ac499e85b321ca2abaa3fcab128db2abc2d98a46908706e44218eb8a8ab1bf43bb544f8a7e0a6441543c585ae1f942058c512886302c0b083c4a80b102c207867d087e4384a02544388160d6c22a543799722f3c78f87c103ae367aa18c74728512d6e397909116b550a61f587c6a84318ac2cf91fd0f894fee17080c505e9210e3c18787108547ae0ac815d23d53fa67f49270a7eb062c33d5363897a4d8a9d0c32d14b136ce0478db32169044608880be858f184486d86670cd20b1a5aac02716a924761a4891ca55f0c2ca1b515586524552949c2db274142762be92ae986b0ca461a4fb38f16003a6cdc30b1f652dae10d929292bf1b6c5b544f3867e4272251c6130945047683a84f2822f1ea44af40d781ae366a08ac1151b3504460888d9a81db045c6cd40df81da366a05dc0bb1b35007e00f811c803b007406f53d9803a0472078c01d01e14f1e5268a4f204a296a9d1ca6b0bda29a29cdd165158d4e0e577935d8b6a29529adc1cd047a) (ReplayFast.packedGroup 6 0x1eac8c48e3b194f42143dc4c95823231fe2f08a178b2e165495b8e89286616824d2d37928e6011c08c84c725ba1ed418b895d00c64a5c199846b286a470c6bf87870aee15e44d291890f56178c1ef9309220e129c9248ec4934b1ed44ae91c328e607c4031929702323d948e68fbd0e4a22ac4fa8a31102a06f411348cb8f6a0c5c4ae91c328e607c4031929726f20ccc2359435023235fc7b2824b162a1cc431f87ab2312273c71d87470e8a3cbc31c80e5195e31ca31fc5e327c63d62125c119098e4b74a3987b5062e2574235943500c64a5c8e18d7f18961c944f88a29239a46243d585e30c7e363c1cb82e3261222a46e6824a894b52449bc431780c64a5c46592a9074e131c4d2846b238604646bf8c4b1eca1ed49bc833f0b723b143fa8b81093e12947448793142e1e5c00980e101de0c5c368862b0c8a190c18c94732312006402387b310220a4463f81210c2a52242cb806f00ea0fb40bb80c104f6211c0804c7f80da230c16482590b2e0aec2f087391a8d2e06034856b0a523b5a50bc5a108e23a824d2c8cb098e04649bc941f2921232e61b87f51e8918a61ac941e88d704644e88f45252a2e3206dc70918ae036a031c9a50ee6232c95487b503de463c23587f7238604646bf8c4b1eca37dc5d4947327fa4b744ae81f105b61e4c9bc941f008e0044744943501c218a403188a7037e30c447a8ecf13e228a46ff85791eed26963da81ef010e463a465c7b503de341c8c7446b88d61ed40f7918f1bca1fdc84e446b8f6a07bc8c78f751bca1ed40f7918f02322744a1a85710bda35fc954846b23121eac2f18cc305ba3d9a235c7c3119611ac76248cb8f6a07bc8c78df70f6a07bc8c78de502321fdc9bc804b0b661dcc383856d192a329c3bb8e450ec5090e3da81ef231e046431582432312232c6f289d1286a18bc7628ca7228e1dca465c7b5048646240f7918f084e470c4658ec5142e3fbc392873112ba37dc4fa947327fa2e0448dc2db037e484429d48cb8f6a07bc8c7824323121fdc08c862f286a30943c980110d73341ca0f42438f6a07bc8c787ab0bc61ae44658ec5048633ec95448cb8f6a07bc465918e8d731ed40f7918f0c564de46f2846b1d8a329c2d9877288d737942d7937883df52cc0f794a30ada497408c87fb294615b483287b51cfa4ff43c78967177a012c0f7862b0f1646243e28739238e1ddc63782cf261a50d42358de521b619fc91c818d003201b42a889a483df4de480687b503de4de43fd81190ada419473e93fd0f1e25a45f986b905aa4e9235cd07b0ff630cc00c818b123603a20f7c7fb0f16109c8e181191afe1ed48c48c7f28e64ff4879878f12d225bc4b38bf316d22ef43538c6529421dcc2b694b905aa31bc3c08739261a35cc3e386b91a2e50d4a4e81ef27a6013c2f98f89117d52e6a50877326f21fec9d2d3a5295716d46f2549d8f16057431c87c7286a1ce49868776a9031cb46eb90431c5a33b29e9c1191afe470c3538c4b1eca5224a40917116294e9686d907098ff4de463f93a49c1317cc70451c38232470a9d2c2d726f21fec3c0870b20194b2e2f089e8a01b16f43b94c7f8b7a15b43b94c4598de436a235c5710bda3d943da8bbd119a1f143e482a51212174439c81570a723b44a4493fd08d530ce2b292ca98130d8416b840b20de3304940831d031644ba601cc0911552e067ba92a8919737dca3987b51fde257408c8a170e4a2c740f893fd26f244245c087732552011c0df8c3318891b1616d8c03167d04663da88cb231e1b144ae8c7f23124e943fb87f5252e3b1408c94350bce32244c58bf3197e403208cc7b51196463c37793a50fee1b143cc811900c20da2782cf0512f14e963da88cb1876463a8a3c5b326f1403603092a898ff1ed4465918f0f5250d463f8ec50f56178c9d29379064e1ed4465918f0dde1b144ae824325522e74985929698ff1ed4a4e88cb8f6a1b144ae9147252e4f4c8c487ab235a0f7c8a3929729561ed49e991890ea61eac8d686c512ba0b8c19a88cb119222a44b590870da231fa465d2971d8a1eac8d6833511961b443c78967169e403404a48cb8fc61de415e8e430f5646b2097c3ab0f8e020c4c9812f11954f4e8a386c529563b1494b87b512ba4f4c4c6896b210e1b44a5093630ee552de3d89434a96b0b0c21853d3a28e1b1471d87c70e7252849e95147a28e52ce76294ab8b764de2a4fce0b2551451e8a3949ea92f062c3fd876f0ad63992325c64b22714f4e7ae87729eb71ec48d6446b809e17cc4f481270baa174c23585390e2a13d44fa8f5aa28f1bc4a514f658e5e1cac58a46c58d8a03bc9e98bef1e8b4de42dc8ec48d8b1b14a5593d30f6a3d1419294970dde364e7b293788d8b52ac26186c5003205c469946c5a956451c1ee86c50f6a0a4410784170822462436487b50de6364c377918e9b271ed49fe9473252e1b149e98ecd12d2259c4b9879117e62ef440c8d9318261edc28e9381291152c618d86cea95f190c3238018a95b037c2d254ab8d8a33dc9e987b50b4a037c9bc90f70dde3d962de918e8d8b1ed4362918f29424f4a362ccfd01de3d949548bef1d8a090c2f18413064a1b142d253d3a7a61dca076c0ed071d52765c7918ea7a71bc425e8cf5174e03bca4e516b809a45aa9c5d3b327a54b2e3f292ca981f3f2c837835b17c2))) (q (q (ReplayFast.packedGroup 6 0xc1c6d081db0b261aa20caca5f1a7a2a3c6b48a8b0db629ec5218a7f26da47444b38bbd14fe2a3c0ca862b1b2631cc5494195951e25bc5b48967169e37340708a7f1b1e29f436d81f1032a0c343c28def0d75373653f8d8f14fa07c418981958f5606526c9c6451d2935a669e8a8f0096290c2dd8a870b7a2a044a8c4bd12a134f61b48f8f1a7a2a0c521903506d2518a69ec36928c629ec52f8a7f26da0da454581f1283e3a243cc879701c21fd43ee8011150e2a4c9958a85195f32bc6444cfb931a25ac8e84c4b918630a491a4ba98b4216943238ba5a1be4c9424f8598969b17cc41149a580da436c33a85250b29236e15c92068fbf1f7c46d933b0c8a1d6c3ac87672691248670f867c91b71f7c3d588db1eea30dc49086450fb2168420d85a3171e4c9a4aed325098923ce3cf8b210f4e470a46dc8f311b6511a479d33b0e121f7c3cb88f306d12486383933a91e71f7c5d488f3082e5112479c6492502106446c801891d3062c00c48db881a103c00c86490aca10fc6b448d98aca37e2460c06316311dce3d380628d8b49cc521833714f518fe7959280825f293c0658ae882333fa46614063a6f2092c3b987b50236463ca5487b50236463c125877300c64a5c8e186c512ba38ec19985370fea3b140c1863f2552305ca3981f11182236414083ab0232410c4c688a91a260c4c5d2855c8233312c7b2812f16b223cc03192970496470c08c89f5162a4dbc3a3874511d23cbc04e89910c6a3bd246cc063252e470c6258f6519de27d45188b150dae3ca2460c7b70cb63ec4216463f8f6a046c8c785370fea3b1403192970d8a25741998e3b02320e9c16d8b7d0c7e196c5b946c580c64a5c12587730f6a046c8c7870718c24aa41d391c30f863d9429b91110fea3b1400385e30f6250d42f3862f197e351c36289790e761d1c3a28d11177a27d4518809d090e2d32362c063252e470c12587730f6a046c8c7870702323d94490891f17e62ef41528b73090e28eca448c61293d14de3da811b231e092c6128772862f34f43b1411ba6f252ac9bc87b502364624125877300c616ec762856d0fc61f3c0a1412f9eca01bc03880732911046e03192970f16092c3b991c3023235fc3da812f12d225bc4b38bf316d22ef408d86d1261a1c2c632943528e6337c82793d28237092c3b985371d8a15b409789731032259c5de896f16d2018c94b91c3023235fc3da811b28e64ff4879831718ca4f4c1f681510f8e10c439c9040862f1ed4097896917e6018c94b83ab0f7217cca1a86c507c63d6a08dc063252e0c5c08d46c5825e259c5de8063252e470c821910b0f2114de8e18063252e04bc4b38bbd286225a45f98f651476121c4609488890f0fb4701411ba386018c94b812f12ce2ef4a18896f16d225a44a081191afe312c7b284870da62c54514918d0e5a410c6eb8d4107da1b1440f94891c5a220c29b811b0ab91b1603192972386121c3698b15025e259c5de896917e6410c91287b507561ee42f994b6890f08648e18063252e04bc4b38bbd286225cc40c896f16d204646bf8f650d4e319424383ed29124de402c804f075605f4a324487a386018c94b812f12ce2ef4a1889731032312c7b28cb70f2209f45ac9489111e0544a5a446f875617e44f4412f825e37942da9378825f1b148e186d312ee1e348e186d3162a1b6c08c90f30da21f0c031929704961dcc3da856d08de121c4ae8e3b199e264c40c812f290a191c3bd82bd05a610c486d934c825f092c3b9856d26f204bc1f3d0c5003104be62591c30da628a47b28b150e5a018c94b8119231a1e3471d812f16b2223c3da895d199e264c40c898b11de263445486db21e61b443e18291059a0b0c3bd83e7085610c47219017056652241c887b701ee46b41c7830f0f62040c3c394350c6e174a243c56d192a431400c82cd22560ae43bd446f84961dcc2b6937909da196458a872d0232463451489f10afa018c94b91c318963d9495491b3134a3254862801905220b34101877b05720acc67d83ed07c60c942378487036206bc06f44ed896a50ba243d37904961dcc2b686590e5a018c8e18c4b1eca0bc462c88d911322454a448bbd1d3511be9bc824b0ee615b458a872d0232463451489f100c64a5c8e18d7f18963d943c382df05c211bc0e288d92912207c02f88830ffe236c12884ed095e121c390885f128d23660909049031e226444e8bbd12fe375c70d87b888df21a4436886b10561ffc46c8827112213b4257848702fa283c40c846e99f741a4677812f113a03ec41182f305f221ac16f81c4992b191c69949a580c646cc9548b150e5a04648c68a2913e24a5c8e18d7f18963d943da895d1c76529c9988083025e07cca0148cb8aa61d8a362c063252e0c5c3c7424b8f6a092c6c944a58d760a8c35b446b87da4e0218bc34d26f1092e2638063252e1ed42359435062e25749bc833304964aa41d382db094a15c46f28c95121618fc3ee9188894b1ed44ae92a905b6018c94b83a726f204646bf86c511a237944bf8c95197d092e3da831712ba018c94b9379066611aca1a84c72386315ca3984a5192a092c3c389a5075618fc8c487ab0bc6363c1ef81051ef918fe3da895d00c638ec7c887b88497131c3da8317094a32544ae91c328e607c4031929726f20ccc08c8d7f1196092c1d5817d0c7e) (ReplayFast.packedGroup 6 0x139c3fa8c3120aa29944ac834306563cd2273c41d09ce2e3c2f588b318620e7416e82ef1fde37dc5118b8705e606c40608fdd17622564a468afb1aea27c44b68c7b1b5935d67678e99162531ee6188fef1bee288c17980a9024a03040d88bab1eee143c74c8fef17e2021c7f08ba4976330c41ce82dd14460bcc5c38bab0bd622cc5308a4113ae29c45358dad07e6030c767927104e2066c73387ff10d21cbc0e24a2385de1b14530832d1481107628f8c31073a288c56487f717622c1c63d8d791ee229b4009841c98f706fc6fb8a6c9763147c51191e51591288e51186fb1d3a288c37d839d186231ec6bc4a2397e60e743dc85e10a3a382c5dc84e70a3e17ac4598c3105ba018c3888a2315962bec4dd87f720ba09fc7d282f707e60304550859b00222ec2511cbf300c61c441ce87b90a3a382c5dc84e70a3e17ac398882113662b1c413880d0fee222c4208a23037e37dc5354a238afa22cc618839d05ba35e417b8d69065a0d0c54e801314d520863d680628ecb0cb499989f68b0f01ec08744e798622fcc1ce84e71042288c2c3901f160e26c49c78a9e8b0f161c5f9869510420e743da876494472084273858717e60e743da8a230d2a1d92511c39d13a230c457686e90d4a06c46bc83270fee427a410c4e70b0e27444108a231fb22bb2511c82109ce30c46fb8999949a288c1a18a689043139c2c389d1186235d41ce82dd064e0d9c5c382f3144606c40658cff14a5139e2c3851f17e61ed4177837309ce1e565c789d08b0f147c5f987b50b0e4e6c661458797e626642c38c31073a1e546e3832706ce2e1c0d88a2319fe2082511c39d05ba0bcc5c382ef12b2288c95d4dc78b0e35d63fc8e7090432fcc8128aec8f2b1fe46188ae9073a0b74527812f1cea0bcc53583270f29161e28f8c3117e60e7416e858710422ba457d8ac713321fe45278dcd1cea2a746e38a6a93331ed448cd415198520862c3851f10422b1457686fb13622a6c86e8bf115d520865f9839d2049161e2c389bf15de27cc57e94990e4a1cbc39885eb116630c41ce82dd1cb23ae4342869b1cce49647b490ba8b0f147c1ce82dd0d0223d498d882115d2161c6fb8d748b0f30c449781bf0dae161c17b482197e6330c2b88c31073a0bbc6fb92bb274635e41a18a4c8a3f22cc5f982dd07c632fc9388c690492208434a80631232147c4cc8aef13a21a0475f8ae893330b745f98cbf11660f8c410869500c62464618894918d204a428e8fa50f8617ac17783731eaa17044cc899f122a1964570504f8f32165c6f4c3271bd13d565f98cbf11660f8c938824910421a54031851f18d2109c4cc869518620b7417783731eaa4194836499986e61c24887451f884e1ed41b986ef0e961a4c78587230f5a512c0358e530a3e0aa43bb82d90fea38a45f49414923330c41ce82dd0afa32f43d68bf3073a1ed49e3482197e632fc45983e318d204a428e82dd1f4a17ac618839d0f6a20845d58b8705e6209c0d8894b0e661c440318f1f123215f42c289d1267e45e248ccbf305ba22cc1f18fa5197e14742f58c69025230c44108bab104e252c3998b8724e21c6c436819b038a086402f89190bff2fcc65f88b307c631a4094851d05ba000c47a86590b8e17fa410c327067a20844cc8a6e90430c9c62d45eba0e628548278a1d0bd628d404c8c3117e632fc2f08821140a165c0608c3518ba2832410c949067a28a44108b86a0e717ac51a8c310fee41cc5c38df7140a06fc61e8a28a0e737dc5008343140941963408ebf8b8e23d2608c5e1186230422f5cebf0bc217ac1a38a008bd7413c50e8c310bd5413e5f98cc3186217b4510904f146a41940658a00a0cb0e7416e82f3140215f44e883431b9a2814a078a0ca09f16d45004fff8d363ffa81ac24f106d40be2f989e8a02f1ea41988709185e1ea43018b1104362cbc80b83310bc237dc56a902f064e0d9452e8a9303060e9c3d88f49194d40be3d48c5b0661405e3d48c5d066140362da8af69fd30cc453c834516593ec61a38a5c9f131b9c9864f7d8de64c327b2c39b24b13d6e5a48ba702de03c226dc5950b32258c02580d700da12d426d4f458dd64c32794c68705d2233a762ccd70f722cba75acc9500313a8639594809c5b0a340a2806c9b4b215c3a383eb1b4933662b3849709c5044685a8110866338b475083311d1647fa293c0d50b2d120e0df833d074e32fc62c897f0e620b8416f889d090641ca198c21b231238b419887af23c50cc6198821b00c22cba198ceb515aa2c8c7168a790a4e2aac1988ec519b2086c5974ec58f4a3914597452786b2518c75044db8a4e136a75ac0871d432b9c7168eb48d7334ac35c4ba58b4216940b78ba49d2b484449c4e2d94f24394573821b0fea2cbc7168b8f16463a5461b8aab1a0e523456a92df16361a0470d8ba9094e4c247244e1b8ad6386a74aca79152638b45c686fb163606fc10d8b2f171e2c8c3fa90e50f2e0c9ca0f84791f2e24d45ea89591c93178c722c7af00c538ee3d785e290b7216c0c34e2da1ca4e2270fc18b1cc9386e3088ed68cab19545a44e038ae2256a6f2c8b3205d03ce079914e9b9b0e7459f4d938b8e0e2a1d6c3ad04fe3baa15fc33d057e0fac3a18e48938b337c4158ff7138935a60678009250d1dae5d384bd09c20c643b586cc9a7b36841e68da103b6)) (q (ReplayFast.packedGroup 6 0x2ec435389d70de63482405c03f17e609fc1ce87b90a3a00a42f58c310f6a0b749e383470b6a37fc3c789e715d239ec7bc468b9f1220822c3c5650ff62fcc1ce87b90bc21ddc2a0c5550ce9139e2b28c7886a315942aa87768207171c48a40ff85ae51b422d818b1cfa0064056c04d17d900fe61882dd073a0bdc0138d790bd622cc5f987b90a3a04cc07f8695015a00fc406905d10a22104081834711ea1c6c1c2838b02ae02a42c3810e820717ac5f9839d0f72147461882dd05ee009c07f8695026600fc82e80ad003600444598b2d06a22a9c47a83f302050d4616e8011015a17ac5f9839d0f72147461882f7004e03fc34a8133007e417459d86ad1af20c9c1a88ad114b2032c1a18af314ea289c6a1916a86a3006c0088b2d0bd62fcc1ce87b90a3a30c416e82f7004e03fc34a8133007e41740568d79064e0f8c19e933f14ea2cf458f41a5802222cc16e88f5001e040e38d9270807f30c416e839d05ee2fcc3dc858b18620b741ce82f711662fcc13a838b0152040c7d281570e5a03fc3dc8133018235e417781a5068a33241a38ee7019e20ec425810f0b822ee49258a4d0dfe0dcc35286a3039a124c05f803f14a2295c524945f0ff64efa0d2cc3105ba0e7417b88b317e609d41c580a91f4a1ee40998d79003600445968af307e60f8c0d280cf107a22bc0078350834b03fc008872d164a352416e88b31f4a006c59683e315a20fcc55383f518620e7417b8275071602a40818157015a03046bc83270bd60d0c0268a7512ea1bfc71481cd0d462fb458f849311ea1a343458b45017e14b401f8018815b30c416e839d05ee2fcc3dc81330bc203046bc80110bd622cc2c280ad09ce09d47d2838b02ae171c087884f107e0692273c0ad0b0a04cc2f0851d0182009c4068841034b033c1a3854081ff30c416e839d05ee2fcc3dc8133004e35e40d28585015a139c07f80ce9013171c7f344e797e60e743dc851d003617ac45982dd10762104425880d0e6209d47d28b1b07160fdc2e3810e834b30c416e839d05ee2fcc3dc81330a3a009c6bc80110bd623d40d28347018627e47c08b16834b0b7447a8bf300c61c44618839d05ee1ee4099851d004e35e400d80110bd622cc17784e7162e27c458d905d068a482c13a8fa51dce38a41c58b1301521a34345880910162144420888b034a161e81280ce89cf2fcc1ce87b90266147401385eb11660b743988eb9101a209c4288841111635a492c85ed17e60ff41ce87b911660b742c280c511ea043c0ab84e6834b0fd41fb81a527c9139e9388c690b0e06921d6cbf3073a1ee42f9851d0bd622cc16e84e707592d9e80192708c7f0d0428fc34714910eb65d888f4833b17ac5f9839d0f7217cc28f890c803712143d485eb18622fcc1ce82dd0f7214740ce801b0e221cb403183ad0c7e2eac5c382f31bfa243402f894d182234345b389eb204a279a5b3c2dd0a3e2ba42c280c516ce23d2686c72d0a3a0014a09851f0b0a2ba2608c485033a006c3888063075a226c31fc7e305de0c9c1a28ee705ae1bfc61987790eb6006420790468a3f14742f588b3073a0b7428f84e711e90eb65f9819d073a1ee42f084850f52004461882dd1a1a39cc19383ad27422a9a1d6c40b063a30c46f48c95225d06760088fd9033a0eb45f9839d0f721ea4008819d182234321d6c33f14b106767ec8f7117e60e743dc851d090a1f8c2f588b318620b741a08cc911ea2eac1798dfd075a416c0ce882320ba1c444ad868f0e36018c1c2838b07ba0f7c054880713e6276c3a986e70c7d3f667b88bf3073a1ee428e87a90bd60b744d489e1158e23d428f87a7159d147e348872d0a3d3dc65f9839d0f72178424287e30f5222cc16e8f71158e171c1c3864517ba0f749cf8679288e15940b093009ee32fcc1ce87b90a3a121432c87a9002217ac4598c3105ba3dc4686834119922eac1798dfd04fe161448a882313ce139a7b8cbf3073a1ee42f084850fc619145ee867902c243242cb4e718eb619243ac8e7100312d164fc89c71689317e3229447082e106462f913106361f527b4c6e700c537a63f18f550c92485c332866d0b2e37a4a3b4f558fc61f649218c330aca0b5422190db0cf5006e00d87729e6b192c81e401b802230c41ce801b036235e43d38b251b8f0d1c52b401b890a1f8c00d840f081a00643248c330aca110c33e401b890a1f8c6e3907b24aa1f643ac801b1ce31a943f1818b2379371e32284849aeb1bfc6e24c2f8022271c4fc85eb116649c4634824d020a460a59dc95b163d25d637f82d706b6091a28fc8b31da61c6c61744e78b8e38740cd9236890b0e745f987b909ce1ed43d494150a3e25d400884851675139e1ce8bf309ce2ee43dc87a90022391c1a38a5089cf1ea45f9839d0f72004472384e718f70d1c52744e78f522fcc1ce87b918620b7417980c10f6a139a617ce670715147e34a87728023004428f8772976309fc89e8ffe8023004420e8bf3073a1ed419890551d892466008841d17e60e7448c8b05204a2bda48cc01117e61ed43ef8918802310743d4833100221bdc617841d0f520cc400886f7202e30c41ce82dd209d004620e901718620e7416e89d10b2a004482749ed893648a24b6d39713d9147e61886fb0f320c9c7fe44e78bc2165ca0a441d883a147c273896d291a2b2a4b6c41d0a3e) (ReplayFast.packedGroup 6 0x17fc50c934f1daa0e644b88849140204040708ba68b0b161436886e10d4a28a22c2c1e10b0a28e41838391078e285461393288b0b0144039805300e2013c0378f2f0e4a226a0f0c58703c216145ce8a35101228d49b1868a901306145124585942a252c51a834b101228a478f81b110161b942c24809813628544a58a350696025c37085871012193a4a5c7a103c223960308a3883cb4ca41cb886683c307840f2889b9e3e28a2410c3450731079650487a1147207940f3882110f217ac4334821837e026c04b8223068628020f2c5870d2507862c38219125220840f081e5035201ac3a5944b0d99219e3d78a1090c714843514821843224a441085870d4520862c385218e961eb4391852121a23c2a405c78f17663d0a404c96f102a08a40f386928ecb28942dc8a008b0f161c3778a348d1728642ffc5bd1401161e50085bd0b0b3c4450c4519869e2802266cb2f16664f0a258ca5d007e403459644ad80360d146d8447381ae165a1f2cf3703d6313429e84b0875b062c339945f238d0cc61b08834834b3d1459a415582aa17cc2f8882682ab1ee41d5872f104d04a603690db183900fe01f9055066100fe01f83310e12219c3cc403f82522c441988df715aa29740c18a9302aa405c2cb80c1007e365a0aac33114ba317455582db04362cbc6fb8ad5074e0cfc5888183034a2ca410c89cd147a335c0aa8ec5194e3164063898507ca20642198cd50586475c44741a5866237dc56a821b165e2c443d68cd714ba04a40c18a93067e31741d38ca70f5e3d220aac21b19ae0cc46fb8ad5165e04a45498c5d26fe2aaa094cc57066100fe1988c5d186a2aaa00dcc31073a0b7400d8103007e00445968a7925fe2c6c7f482f301820bbc0948baf15ed04a67cd807b96a62b9a01fc01b0022040c59682ef043204a401f83ad24c2069201fc1290432006c081803f005217ac4598bf3073a0b745888bb90f7209fc28e880d1762214447a815500f600240cd925a875b006c0818011165a09c652e8e7d28cd04a600d810300222cb46188bf3073a1ee47d88dfc820709c40948bf3073a03fc3dc8c3105de4b0c7278003020611ca138c12917e60e7407f87b918620864138863f1bf909c65f980ff073a1ee428e803f04fe00a42f588b305ba20345d8885111ea05541fb83e313c20eb403d800927d105565f9839d0f7200fc459927118d2066c2e3807a82532fcc00880ff073a1ee428e803f04fe00a42f588b305ba27e456883e324e231a40cd8129104e203440f894b122e055447a85c71dfa01ec10c85fe833b431c031415584fe1a6c38d873280f700fc5f9827f073a1ee428e85eb0052209c445882310d6203442888b305ba07143929259016a043c03d815716cd03fe5f9839d01fe05540018219033a06ec5dc89ef075906ee52781b38b762be20cec0ff0022000c01f81b11efa1a94410415597e600443da80ff073a1ee428e803f04fe00a40d8801b0bd622cc16e8a591c8e2c342e0868b203e382c57988271116067453a8bb105ae23d40aa8aa706b6091c0268bc3162e463c0dc8725101249620aac03f00522fcc1ce87b90a3a09fc2f5880d10a2004445982ef06e636b405a810f02aa47ac3b2419d85de086400340ff807e00440d981bb01fe06c40df84cc81ff00440dd8a590366067453a80ff154e0cb413840ff8ff60d6c07f42718376004452c8c31073a0b745bf8dff0366067401f85eb11662a9c6d683f324e2066c1388a7505ae27e43fd81b11b8a39f4026824114360534256872f099b1a9458b44ad805220344118bb110a2201c47a8577021d06ee0d9819d0cb230c45f9839d0f72040c0dd84739bfa06920ddc7fb05de0c9c92580ff1dcd069616e85eb007e00a45f9839d0f7214745d888f504fe196461882f30b0a24541d6889b13cd040e01f8bf304fe0e743dc851d005217ac4598c3105ba4bfc7d9834518d20bcc6fe905d034a161408141b38cb200fc01485eb18622fcc1ce82dd0da206cc3dc851d04fe06ec97f8fb3068a37f43c7905d12d63fb20ddc0110376274c52083ad1efa293a1d6c03f17e609fc1ce87b90a3a00a42f583ad169906ee01f8bf304fe0e743dc851d005217ac61882dd068e16d46ff8975122a208c03c83ac8367067401f8029002217ac459839d05ba27e452c868b160206cc53a86ff0de62c5c58f81c103723b3c34088f50e5e387473388870e4a49620d9c011007e1a2c58086d10bd630c41ce82dd037e0d0c58b8dff16fe1bf4373858715c62c7c28d80470a32145c0d984ad0c6e1d1443188e5099906ce008803f0d1630c416e839d037e2c5c58085eb068637fc5bf858703621cac59286a908e606ec01489f903661b9c58f8ecf100e221c45992590212200c37e8ae3008e1b443fd8f9f1a4a2d14938829105261d1c124801904521c8c0c588770ece2ef43e6862b0cf91a2e7c48f7d25622c5a2c3c9f9005206fc7bb8b170dce3b3c58f419d8ff615942c38659033a00444fc852d011e00fc01485eb17e60e743dc851d04fe1a2c58085f31cf630bc592905d28be06fc3be82d714e90676368852d007e00a400885eb17e60e743dc851d04fe1a2c405857d12ea274c527819d0be6417441181bf075925d601f8bf304fe0e743dc851d0da200a400885eb18620b741a38dff0f1e24544b78f7916d20fdc0078e7b07ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b43c78a1d0da62cd451441a5812e28340f0878b00e601c40378053009e01441f48cb7118a2ef42d68c89143a28840d2837c883b06bc502870b142a025c50681e10ada107451c84e7147a0fa465b88c5177a333c3b244e7942a06bc502870b0ada226c20ec1e1035e281420e88c9118e2314454896b17e62ef43c784e7147a1f8c6c387ab0c9228446ae867489cf1b4c5148097141a06bc50283e90f8e1acc82b8e92883b025c50681e1013602642188e4310f628420c2c1af140a061420e437d9daa1b4c04b8a0d03c20df220ece7d14490df68438c19196d025e404841d142a0df450481e1035e281404b8099140216d42de8a1d1432431464a80190406139c5088411064a038428c88c9118e211c5f9810101823f0c51c8d91197d146650485ff0f4a28e2273c809083a28541be8a0903c20e4c99482dd1192231c44e85eb05e63f8c51c441d901206bc502835b0a3210740d78a0528da1bfc273441d835e28141ad8185144a107428cc1af140a0c7c18e881b01de10d61018fd523bd1076028805300de01c4039804f1daa0614512837d141207841ff946d142210d469086d31b62159400d8a390c861fec33a841d140110d60d7909b14090df60d78a0506ae078404b8099140216ec2da85bd144a287450c8c95218a006469d912b04060f74a368901142a038465b88c9108e040406085971f860c14871830283c3078440442638eaa40e2121c7fb05ae259c5de87c70f8a0f7460593150316517c12182238dfe32e20f2c1d51ea107860f08a15069a28020f0c68b140206bc50283470b6a282450e8c1f1f9506be1118a350a321af4037807100a201cc027805303c234841118a350db60df451c878f12e620640d7873b1462098c0f28a1484c71af4037807100a201cc027805303c234840d7873b1462026c04b8223146a1b6c1be8a390f1e25bc40a822903e228341318355141212b44334263940201bc038805100e6013c02981e11a42026c04b8223146a1b6c1be8a390f1e25bc40a822903e228340f389711092202c0d88099211a28442568a09063a0c840708101018210d20d7ca0100de01c40288073009e014c0f08d210136025c1118a350db61af43c7896f102a08a40f88a0d1ae618ac0f38b69101606c42de85a10b46286425384b5097203bc67680df003228c413181ae86fb1af4037807100a201cc027805303c234843d287a114223cbc39d837d142a35045df897486fb1af4028807300a601c4027806f06fa28243d08f2f044628d40f08d210f4a28444af8a0d0db6025c04c8c9b06aa2cec06081b11e8621dc43f8937109233940f3832101c21baa59dc3c7233d0df6037807100a201cc027805303c234841118a350db60864177897512de20547e686bd04322cec51292c306f92cee1118a35140216f42da8a191f2628724bac223146a01bc038805100e6013c02981e11cc2348244dc79f14711af644d86bd1471252e1aa947a9137088c51a806f00e20144039804f00a6078469086db113614643c7489b844628d428c889b141225cc40c896f102a28f4037807100a201cc027805303c234841118a350db6026c04b822903ce07c450680a1142a4ca41cb879a913728f4037807100a201cc027805303c234841118a350db612b43cdc7ab14211d963d08a308d7b1e7c51e42238446226a2ffc3a72651088e1118a150bfe021c037807100a201cc027805303c234846be8a0d03e2282416d832b0fee026c04b8a190dba08a443b8937169e0c4407085a50f26129c37d8c4d1da917fe1118a150bfe28647ba87648bff0d8c3cd422384460d2450042238bfe28240f0821904464ca465b8391072e0f7450886bd141a21ee1f487ab14791af667486bd1d0e30140d48213232a48cc157838f0f6204ec00f42238bfe2824037807100a201cc027805303c2348404d8097119221ec4a586d10dae28a474c8c61036228340f88222929721ec4238a0900de01c40288073009e014c0f08d210136025c04c8f43045206c40f381f1141a0d645c8830501c20304375c101140117fe037807100a201cc027805303c2348410c82ef067a0e9c99488c910f617fc76a86d71f9917fe1d3833d2652231c5f988c910f61ed4037807100a201cc027805303c2348437d8cbf0bfe286436e8e9d1e8517fe2f090e51ef62744a0a45858916165220ec5bb0b6a28943098a1c83c310740f08a350b0a06c4028805300de01c4039804f1daa1b8437541e183c20144029806f00e201cc027841d1daa0144039805300e2013c0378f2f0e4a226a20ec5ff146a1ba45c685ff146a2cec2c281b11296005c504841d12e92cee00b8a09064e0cf484f87f7142925d6512894b147a026c04b822303ce355439c80171412086c51c8d2b142a0e9c99488c7118a2fcc5de8e19197d10765128a3d043628e443c8bf3083a28443d88d2b144231d450a494b8dd22faa2ffc5ff14321b942c281b10dd7146440545ff897a08642c286eb0d96374467e87570bfe0842472d31903b917fe07785a48b0b17fc51a858514120d14028807300a601c4027806f1e3e3b540df86e1101517fe2ff889b843628e22ffc05100e6014c038804f00de0784797807300e201bc029804f19fe521a2c2c585146a23942c2821b1469161e69e87c08b0b14643c5805100e6014c038804f00de025c04c85850182) (q (ReplayFast.packedGroup 6 0x14603a89fd0fb601d44fe8051001627fc4fc809b13ae1b6c03a89fd13c200ec1f193711e01026e07f89d9013627c403a89fd03b21ef492f409b93c2002c4fc80390076026a0e3c9ef0b5a279a03ac9e1001627e401c803b00ea026e1be8c2080eb278400589f906fa01d44f381c7009e03fc4ec89f10862276c03a89e7001627e43da89e1007200d44ca803b13fe1ff404d878f12d225bc47e8bf3102a2da485386a70aba1e0c4fa87ad0a6627ac4eb85ed204a089c13c839120ba06c4183851b1a15026e07f89d9001627e436886db13ae07641ab8c8323d2423c101809a8863002c4fc80ff13b2085c36886db17b6275a10bc00b13f2078601c80370f1e25bc4b38b69169e43a435341c7801627e43f181e080eb002c4f084a100e901e6851809507d2277c03bc7ab13fd01d600589f9007600e461089f1042e25bc5b48815086222d407f89d900f201dc01a800500ea1a2c4eb86db0452089c35382c10f0a1a240e389f510d221b43d387af110651f44ff900307c60e5c1c2468b980e17fe4f1858f8b7a274a250c9e106fa27e2218c00b13f200e401d8d1312d610c44f886d3189910c600589f9042e0df61a689d2842f002c4fc878f0da21b6410b40ff801627e407f89ff0f5227ac3f187e50fb627bc4f089fd0bce0d0465f897f12d60df20f0c5ad13dd03fe00589f901fe0d1c4e940ff83c2278401c803b0ff61fc44f789fd06fa25a44b780ff16d20d8e1b189de86fb00ec01c800b13f230844f8878f0b5a16dc36889e7042f2cd44f141e1801627e401c803b068230844f881e113de085c3f789fd06fa27d42ae893916d22fcc4b78cbf0f1e178436c89e313a616d47bd89e686fb002c4fc834113fa0df44b4801b0f5e277a1bec03b0072002c4fc8c2113e21e3c36886d90db61a8c35289e313ae07342b6848d10de037c64a8c8f0031085e0f089ef007600e400589f9068230844f889db233a229c4568c3112e6421c36887ef0d4a27f40d88d0283c3002c0d7c9f9020316ec4e940518f4a277a005c1010fba002c4f8821b0fee1fd44f789e113fa27fc01c803500760144626893f110222b48bb8a2f13ae31744ed4051806e1b4436b89d70f320d7c4e989db03060fa402841018fba27fc00589f1007200ec4ec87f70fea27844f781010e7627d40d78c4d0daa1b5c4f18c1713ad06be10d89ff0d5a00e401b893f16d222b44c787af13be20b467890af0c5627ac4ed84a118c10406340803900761afc5b4898f1a821f140f085e2801706bc005810104361fdc10b41e18c5e078210bc7c3007200ec37d8b8d000e178c10b83638aba1ebc4fa42178df62e344f789d913c227f449c8bf3197e179c0f0c7b113d5002e005821b13f9002e00581af8fba27fa005c00b0fea27ba005c6ad035e27ac4e889d303c243bc00541e1807200dc01d879918c20c9c1b189db13c20fa418988ab11522da4464855d1baa38ec4fa41af807200dc37d879918c20c9c1b189db13c20fa4657410182024d5c4ec4101a84627f408089ff0e061ab40d789e713a227ac2f681e113c22fc41b389ef1bb616ac4f141e1a84627f401b8d5726be276a0d7d42313fa1c0c01b879926be3a0c19389db233a278416d8d57114e0e9c2f08c31209d040638189d3284627f401a80370f524cec3f089eb13de27842f3818326ae276465f833f12fe211c2d781010b72279c0608f9b13c506965e181d71b4106164eb8fd10686274a04cc2e526c9025e5ef8d4480e7514c5744071964245e48f8406f84362c02029ccc3073a25fc44e9344809f013c51a81af140a014ca118a3880a706bc502804f146a01bc1b28a0906be283416d8a01064e014c50a83a70bfe2324463889d17e60bcc65e80c1143a3fec2cb406f809e28d40d78c5b1409014e0d78a05009e37dc51a405186524a4a027c80900a2014c037807100e6013c04c8ed5042e1b7c50c81af140a025c73e8a14812f0144029806f00e201cc02780991daa085c36f8a190ada1b440d28097147a1f8c3bb409780a2014c037807100e6013c04c8ed5042e1b4c51686df143206140f38097141a07841be83e9119223144548bbd062631cc0708c22834b0144029806f00e201cc02780991daa085c3698a2d0e721d4c0d24217813207843c78967169e085c21887a5023628e2218c05100a601bc0388073009e026476a8f2f030a079c04b8a0d03c2284404f8a3d0f3e163a10bc1e10f1e259c5a7818503ce025c50687af0f4e284404f8a3c81373f542d140998eca285434581af140a1bfc0c281e7012e28340f0809b01321af451e821707ba10c446488a91b1a1e6a35ec765142a06bc50286ff0d7a3a4a10bc7e3270a4a043a98ea5042d1d9634581af140a1bfc0c280970ff61d9451e8dc5270a1d4c10b81a91ce11d9634581af140a1bfc3fd81af140a0b5c0c281e7012e28340f08dc51c561e0439c8a1b292e28441718d1c8dd72f3c28a46bd830a079c04b8a0d06fa0fa496688c88d1728940d78a050dfe16b450e85b7166a28622f5c56b223114662b2801889cf006c7a6441d8c2221c20c2c1850d150df604b8a0d03c2026c04c83e9086106160c28a2d035e2e6450241a5947a025c50681e107d22f4465b4185835e28140c2870b083a28941be8185142a107451281a5147a025c50681e1013602644b9881908620f7c3cd437d83c2) (ReplayFast.packedGroup 6 0x13c23e487b800a013c66941a7800a013c0d34877800a013c48e4869809e457a1d9c04f0765048e002804f0245070e02781c290cf013c4864849800a39da423c04f1de120be0278005266120ae002804f26a9209e002804f2671209602780051425208e00292aa903f0014027918a82f70014027817a901f013c0028f4a820f001402781068d6b013c35a480d809e00144a943ef809e00141f7480b800a013c733427b809e001413d4809800a3e62403c005009e3fda1d8c04f0761200e002804f1ad91ffe0028e1c8fb7001483141bd800a013c0de47bd800a013c4e44461809e0014230479b809e001473d4765809e24523b0c005009e395a365c00510051afe002804f1d651af600288068d4f00143ff468b800a013c5a14653800a013c417464f809e001441545ff800a013c40745eb800a013c4124081800a013c040458f809e20322a1c04f104d017e027805e8943013c4114431809e2d6220ac04f103d0f260278d24878b013c5a342ed800a0bb21bed3a91dba29ba08dcb1715e62c7c340857102350d8e3918523289509e63ad944684e71df46c182d8842f1bc49b141efa55a19d20d7c1af0b2907b686d81ec835f2e0424f411b957a2b4453a8f8d154d02be9298abc8147491c59140798e16136201dcb2d157a2c7c58b8aa70d02395201ccfa3246500d649d81de8017013c00288b305c62d2c4fb83f31d1e3f041fd853f1cae020405880af111623d46d6838d04e63daa002c03906fa00d44fe800513c200ec4fc800b13e63c440f740758c864e3201cc9e30076163c4fc4037a4521f0416a8da0806b00e44f7800b13e600dc0518d43006900e600289e101461fcc30987c1006e028c00289e107920f2c8944037800a278405181af13de184c3f987c1179e00dc4eb800b0bd627ca01bc9f1007627e437080a30f4a277c3d089f50d0600e44ec834505ba06fc01b893d10f100e605181af13de184c002946b13c100de4f8803b13f21b847e84005800a01d44ed80a3007627e400589f300f222b44b9864f210e27c43728362800b001445689730235001601d89f900ea276c00289fd007200dc85183e90f3e27fa08dc0a3000a27f401d89f900ea274c2dd89ef0c26109c005821713e500164e9803b13f201d44ed800b13e600e401b800513d61ea44ff83e9214622a44c68c730c5616f45a489e2800b013c01d89f900ea276c19a89d3084e00144ca811b13b2467416d83a7114e22b45f98c3112e61ee46818dff23a217c413f869d2035046e051803b13f201d44e985bb13de109c00589f3023601e44568973042f474436885bd0b2e278c7ad84bd273248d203cc03b13f201d44ed8335007200dc03c411b807627e403a89db066a00e401b85e100f200ec4fc800b13e6229c5f9887d13be4d3c3d7811a80eb00ec4fc8075042e27fc00589f317ba1d8462f4217807627e410b89d7069606bc4f789d304f2028c64a800b13e600ec4fc84bd169243146a1862b003227c410786e123fa35ca0d7c03b035d0df6051800b1a8627ca1b1cd4313c509e62de89e2842f00ec4fc85ff0016506c4f940a3807627e405189e6830b191c67e40ff85ae1bcca1b40a38b6a274a04dc2d51b3d01de2a186ca8077002c4f98c3b001627cc01d89d30fea16e44f7403b8f3a278a01ac9d30b72278a005c03b001600d43688792806b00ec00580350d0230f44f840358d4e24fc440809b006a061401a86a7127e22b401d8077064e0d7c8ce40778076002c3cb40358076002c4ec8cf900762764353893f0016275c01a8c3713b500d601d89d3115a220401c8035006e0cdc1888313044e0b8c0d885e31b9e27841f48076813700ec0058c3c8077274c4fc809b13fe00ec4f085bb13de1eac07f89df13b60f7c05140ff801627e404d89ff01fe07860e394470eb63ad207fc9f900762784005809b13fe03fc3d489eb07ba028c4ed8419082a105c4ef921d00321e7c4fe910711b227ba051c9f903c227e4005809b13fe03fc01d86450f56277c051879f13f9028e01b8039062622a446488a717e6278443e83970bc2402c216403b8016026c4ff80ff007200dc0f086450f56277c01d83dd0816490c4ed879f0aca0c4c4fe88a7003650144ec403b8f56277c322907b00161e9c4fa8689007200dc01d81c7288e1e7c00c873913fa062c35f8939127e006c45689d91816252c05189da83c316ec4f741c78ca64b2207fc33b068e0d341a789db13b227844eb8c090789026e04d89db13a60cec07f89d70db6078207fc33b01fe27c40f086d913c61bfc59a85b513cd04062b6945481ff00ec01c8c20813700e401d89d30136275c1a780ff13b216ec2de85b513de278c4f38101184227c2080d2df0932446c89440ff93a60d3c36d89d30b6a279c2de89e30b7627bc01c803b18421e3c4f8896912de3e4c7bd8bf316d227f42f08cc306c5026e4e980390076026c4ec8347184227c42dd85bd0b6a27bc4f189e70e0a4ffc24c936b2251026e04d8039007616ec2de89ef13c6301c86289f1229230841a689e081370d5c18f912b103603bc00c80df097e16ec2d0864313dd014607791de8017014400589f90ff601d608089ee80a303fc4ec800b13f200e401d89e100ea27f402889db066a30844f8809b0da21b6436d89e313ae1fbc0ec8bc3038d026e4f0800b13f201444ed8335042d))) (q (ReplayFast.packedGroup 6 0x434a26fc4df161e1fd40098a77048a2c643b58c251fde2b4c5a1921915221e4c60f8b2f1642507c23c8b811f2e3f7c49689350b422ef45ea862b12922afc3d78dd7164d137e60f8b2f0ed62c8452d8245163219642dc8c5d15ca29dc02587070e021b5c63091a524321ebc5938b331bae26344988d13278a137c6274701983e31743838c61184a1c043d88d988ed723c43b58a7691e337dca078c348ed72e3c58786ef14b608640258c3b15521e4c3cc876b1e2d14c629888f0987b202434f48f18c9e23c261dc30b1a5630d63778a1290bb17ac42e4c2f80921a7a613c6811d2a345a380cc1f0fea4692122c6fb171a476c3808b8d184d045e3808245022d309e5878a5b1d164cb2611c7ab157d229666588a50129307e8848c1e855f0abc9f34c218f5e2afa0d4c1a90425307e57287df1dc930660369027028e0c0a608c8850d15031606280cd13b1301615e877897bf12fc6de4bcd969212f4328929c922b0d1448a4b5f8e72313a4c3c543112512ee25d8f3a922b1b840df8bcc825f0e9c17c8eeb01821a7c23c8ce080e712e400c406f8f3e2c0a00bc06f002e086c3d3943480df24542f1803f025e29ac00b8afb0f1626cc0378b0316be2b1ca418073150a06fc16e833d123901ce4c38af9025e2d7c8728ad9158e24542f18a6b002e2bec5c78afd0d0201cc5748b43153a4c2450b84a70c222ea2039c98715f2293c872807296bf261c57c8b5f1eea2a125afc98715f22d7c48a85e30f1601bc581839d025e29ac00b8afb084e261c57c803f1ff214ee0df82db06560bc461887310a752e5e8e385650ad6387c00c4b5f971e2bf24c3c659025e24542f18007149e00fc00b8afb0f1601bc581806115fa24542f1812f14d626cc6838ac723921cc46d283490bef40c431986350bee17e404c49158f1601bc5818bdf002e1c9457d412f922a04bc5744915922a293a40ec81d0ca5245648a8b5f15b216e45cb4915972e261c54283650b7224524c3c9870bc226cca118597160603043fb87dd158e00fc62e887b15392e5e82a8af8930f261c62b8a8504361fdc3ee87f516062b1c01f8af9074e32fc4c28819149e2e5c62e9368922b370456c412f949e24540978a8497ef435c3e3412f8b6604ba48ac9b3019616cc2d78ad915f21c343ef8bf720a200fc5638b0310f62a743fa8dc2802f30f400b87f7158d04be60b8ad8802f30f400b87dd007d005e61e87f5002d01ce2d98ad8802f04bc6028b030f861bec0398c11002e2a14351891501db124c37d80171e3e24a443187b301da083464589f9258a412a076c0171e3e24a40ee828d1832104c0764c198df627e2608c073149e2bf457c8183180a2c0c6088a85074e04bc53583490f86001c2f18c190f5e2bfc67783ed057e1bec4d98d490d46126c249948b14724ebc518806d0a5a04845e84c19884e26cc54e936903e224ea608cafd084e1bec57c8c61153a4da40978a6b03e20d2460888a91a26363c18985e301c21ebc2d28aff094e1572608c12f14d60d246028b03119226346ea904317be178a097cc1115d204bc8818ad898234d7c097804d180a2c0c48a8a8520ea4d6248aca4f153a0ccc213936913660b6c7c88914825f301458184271366293c9ab8a85067e304454e936905b621ec48e8eb1025d30461af8dda980b1e2c0374bdf8f5e2bfa5e8c64f13cd2f0e2d88ad8977f051c7ab4bb58ca621cc0fb40379a9200da431c6e710c52ece696849b1f952ec619b8b64975f31dc39186c320652eae3cd87cc974b25d420a4b9d979e3c725cccbcf23092e467ae8b49174e1bc43aa8f148d8339fc36091b096ff472c8e040378fe22ff43738bcf0dd600da5b3c6f116b715b43bb4b59849e1a9a5a9cb211612295453891c915992d362a890e0968f29245288a4514aa28545274889803210447d5888901aa0514130838e9113312c7fa888909892d162d18b91180a16940b88e6896871fd461b4b3d81be40da51ec4111f5928e6a138e88946b14a47ef8ba492570e5c4954a318cae459a0d2c705034a3dea50ac1f1142910ee035843a945f0f749b84a2d8396022a3f6c79328461e643f68368945316e454c4a25849e202a510c61b092a2ed2297c7c11b420b544ce451189361aaa0bdcd110a2214bc2dc843102f5287604088930585286656d86dd161128566448d1b1f79284e3c987f517d60e8a508cd350ef5283641f84a0941350748d04a05882e4452500cbbf169527fe06c911b00d927f62d280e11d1d27e66458cfd1e56006239bc05f0e6d27d60ec83571bc641e24f9c9cd137e1cec4e1433183960cc24f8cb2d16362eec59149ef8fca102c3ec49eb815e233a4f3c72d0e5610524f1c5d90baa1ffc2f484a092371cc448d49e18d7a194a4efcdf315dd21a6487897f131a174c2e889f710d1276e194827b115220aa4ecc6a70829055649c8b6917e6263c8538cdf0133193c20a4005800a0262027c04f02a9275e0278b4493a7013c82e49c9800a013c77949c5809e3a824e0c005009e40424cac005009e2712241c04f000a120a48dc00512350bee027800505f525d60278005289d14ee002853a917f001402788be92a7013c0028b5a927700140279154923b013c0028e14922b001402789c0805b013c016490d800a013ca0c4065800a013c032489b809e001486a487f809e0014834447d800a) (q (ReplayFast.packedGroup 6 0x6fc34087df007e1eb43d780170bc6004416e895910f224e444c82271e46215c45888cf03d61afc634432b8fea004c8728ac314ca39bc0238797064e523456581bf0d021f7c01f85370e621ebc2f1801107ea0fdc43c893904563c8c41140f38fbe00fc44b8acd01e62a5c82a8a650656523448d8aca90571ebc41548978fea03cc3c990e50fbe00fc415948d05de507c5c08fdf0f5e16842f1862b00224d42415d48d00c5205e0bb83ed19dd1ef64bf898d197e0ca42f989e68f2b303443d40f3a91a03ca230ca9b1ea60cf61f4893a81e7415403887df15da274457480f30be217cc01f8aef158a0e9c4d782ef14d24aec8728ca1067a36943988ad70b1e10544208329131a22743de8cf28653337c74d864e81e71f7c01f807115de27445748ac5074e26bc1778cbf12fe25e44988d13177a337c74d84610fea439456b86d501e6004c53492bb067a316481f889a81e71f7c01f8cbf130a20644bf88a900e226bc54d882b1aae4dfc1f4832901e6357a230c071291a2bb20c9c3e91535029e053830e80e3064ca4684611a0e01c22edc06b277501c62ed846103261fd461b87950aca00640a68071115211840c98b8f0afa274400b85ed0fea33e45a187b500c61ebc017881713162fcc2d992ea902f064c3ef8f49007e304c6d585e308c2064c3fa8cf9171e1f7c01f88170e8e0a6414f8a71159a24ac551481780c61c44038819308c21fd467c8b8f0bfe25543a488a90afa274400b85711686178c01792fd0d0216cc46882e3148901c60c98b8f0fbe15f44e880170bda1ed401f897f131a409403182810f5e178c7a4807123e636ac1cb83a118261cbc3a389a901311e562ed81930fea1a6432389208d3300643218df88bb71184683808d012211840c98b8f0fea2d0c61b85db0c5616844ae85a28bb7064c3ef803f0bb62dcc3d789fa8bb715f44e880170bda15c44c588ef00c6174c3d785db0bc513ce67e91cf0031120e17a88991142233c40b86990b2111865a1857d182a37ec60f8795002e17b42b8846103261fd40098c151686225c4bf88ff113a347c0df8483149613cc7f792d08907207437185b3090639ba44bc0170bda018c6618e3a88c3242c6fb84610d8b1b145118a5e88c31e5400b8b43182a15f40c9846112fe30d42b8857d11a2452c16d8b6e88c330544858b43032637dc3ca80170ae21f7c01f9025050230ec5c78b6f0afa0ff462f914b05b6234446788970f1226344968b69115a0fec68f92dd1cb6314c2308d1698bf15f46fd4c3b832615f460a8b43186b2e3c72d86811bf51e562be87950325242e0c987f51215305637d8c14983f2d0c5b74c15971a064a5b7ccdd15012d1e3d78efe968743940c9481d8056009c2c84025903a009259bca41261629922d5c4c3296216a2176c80b05d9137e01084c48327064c3b9934b032700146be80050326137c1ac85ab0b5e518c5254a138f8a1ebc86044df83263c1c50981930bea00fc6c584df002e18bc71b85e3197e16bc4bc87af177a4a3c52a4a13832617d401f8d8b09be005c3178e370bc639143778005032617d401f84df002e18bc69b8a130e72351c1d38f0694271bbc002857d27d6431c10686a308e245ec50881dd1e3d137e002857d13a21ec408e85e309be001a48cc62f177a23343e482a51476174c0ab88be90bb1d2c03146f581520494086461f92520e3a002c005032615f49bb410f821e213434545db93162fcc3dc898d06e60de48f88c1523e501de2988662800b064c69887b50c3e021c6ed85db032601dc193803f0afa274400b862f0bea00142f189fb1e922d4c71b82e3131a292453288a91761001634a862f0ae217d437a898b17e623bc81285d10ba616bc1408517024e266c52089d309422d1c27880048deb1ebc5b9461f83264c740c980771a52064c03b803f0afa274400b862f0ae21a0430f8e551c91187e698819280ef176c30f86f5097a3cc403b8e848c3f1bd425e8f0b00c5176e2be85db0f62005c42e8193007e187c6fb8e108bb721740c9803f0afa178c48c898b142618bc2ed8efa942700fc6fb89fa90bb064c60b8f068c3f17d465f8f051a61064e42e857d0326176e3ce89d083272174383808703263174536879906b22a1c5b78a51159215f400b8b370ae22d844bf88ff113a16442798479036206fc3558b0683272a7c2ed82e30bc62174383879914262a1c1b28beb0afa0474584808703261ebc6b74193953e176c17185e30f6a15f442e870717d6284c543811d13a2187c04393611b6a41dc03687990d461a9424681d305fa045408881928bb715f442e870717d6284c543811d13a22cdc3cc836521ce29b45848a51007e021c5648a9f07d20c9c7138bb10bb6229c5f987af25ed284e42e870717d600fc0438ac9153e26dc1778b6f10f523c64168ac890bb15f45e3476b843609121d1c7a5048b0e8c87282451c191c0666f82a50d15137ea0789d0830f21740c343a3a276091612284df010e1c1c509424589be1dac1228a170d72284c384824515ca307c26f876b142e1ae41d186111752129c99a8b2116321b54554868114b62cbc53b833703e21c041718abf0f5e434c599893f21b222b43158d6b06251ae63fb86b9146a1e4a380c4df15521dac59081f114b60cdc5728a17048a2c643408c1f165e2b4c1d18fbd0c2222ac5d48b69094e) (ReplayFast.packedGroup 6 0x2d6e00b8b010dca1b6c3708ad915fa350c57d4af98ff62be439c87c50f8e2d2c31583dd15660ed463a8c3516b531d616b836108a930d636883b50ff607943da8017160229ac37286db0dc22b6457e8afb0ada33f43a58b350096062c6da86a526c2501c33d862703a604544ac4b5b95f2005c58081e504421e3c1218a6b16b6293a121c36104852d6e00b8b0104421e3c4b78b6915f21ce43e2862b0ff630d456c856d2326517c67e8c7495f3005c5808b5b149e471c2b68af898eb2bf46bb8afe98bf409c2b591c696b72d6c61dcad9114b005c4528b00983f1cbc2184b5b85ae29ac16782d5002e2c041108b5b0f1e25bc5b487fb0ada52bc7ae867d15fa06340c58d7700da006457f84fb0972155a5adc7fb002e2c043688bd905ae29ac3728b5b15b12f663688dca83cb2c0c0f28b3b153a1e8457f801716020f1c3d290ed15660c041b08a6b12be2bf400b8c1e83cb2c0c5ec87f3078e1f048038d9f051207540e781e5153a0d5435f8bc923621e0419086c3206d07963d08aff078e005c58087a521da2acc0f28a6b12be2bf460fc5151c012f663f983c7002e2c042c38c1488a71ebc9364191832206ce5a18ae88323293c00b8b0117b206ca0b0c35528da114c0c8816124612f661aa8e3f183e42041808a4f00962f648d3806d01ae0a2461a8ad909161afc8e38c4128124c5261ac0170b7a2c025ecc611149e005c5ec8b00983f005c58083c3204e436c5278bd98b2a125457cc5bd15b108861108c1f16862ba457c8ac7064e005c5808a4f06760d3c54e8a6b08733f2c30886bf0ff621c433a8bd90872206c5ffcbff08e5306e17f859697b30b5c22a92ad28d92be600b8af91601090e39c824295f30d34527429f8d0231944a94221802e2c0463d8a8482470dcc68c406f802e2c040378b0506e6109ca41814f1a820e4c1a0882d1826043c091842c821f0e4c16e88c9118e227445982f3070a479c14f8159015204940874123802e2c040378b0506e6109ca41814f182635041c9834102a22f6409188c708560a644e0412387260b7461888b305e60e148f380fb053e048a0a7c39305ba0d044c6898b132622744b588b310323324179878f070a479c2169021085608840958293029e02a460d406f80de2f643228af880df01bc0ba801716022f6457c87e30cfa15b4612cad9114b16f4527406f802e2c041a0806f0f1e1b4460a88a5183f2f6457c406f92d2006c03748a5802e2c041a082ef084e1f8c3228bdd0b4203844528a9d192a1f3c4fc85650ada456a60aca3f15d1302644682c297b3005c7af4ba38d1a1af25c9ce7d15b12dbe3698afa9687005c5808a3f8b6a293a51bcafb0f522c6a514c071048925664ac838e934733f451b4959a726099a0e6c1cd0dda3d3a44dc2d71ca63f2a35cc2d708aa2f646e2816319f912963408c4d094a2ed22fbc5f112b1054e0a98b431555054e0a9821b1551054e2fb8a290fea309451f86b918fe054a35cc5f714522dbc3fa8c25147e1ae450b41538bee28a45518b6f0f6a1fd43cb832700c62a843e1889b14c229144d18a970e621ebc54a8f491c6e49a483f887d194e1d144c2815310322dce39788768bef2dbc5148aa300c62a8444d8a61148a268c54f943b1532021c54b92a70e62369471d85f723912dbe37d8a3f11363a2c54c8a450f322dbc1b48bf128712dbe51f8a291d16285c9b08a3f1d162a6452290db28712d0e5a1910915312d0e3ef943a9453226c10d86ef155201846958ca29137226c5148d89155528a63e18b43153e226c522821b155201c454d8b6f1a8628a25b7c21b155201c454d8b431136036c5a8cf1100c52d0e5c7889b9136415454f489ba84637dc44d8aa9182e29ec88480129137226c54c4a3f9536288e038876a9443380c579495da5c64fc24acc90f2199252e5c987fe925716d457442d18aca15ac3fd8de7204e2f640b1818d143e0b42490c34b0db607c43c78b512145246e25e86f119ea4e64a56466193262064330490b8f5e2c7244bc8970ed52286604894a907b1034207883d0032110c619483d881a103c00c85650fc6192433e470d85aa3992380c2db174514362b687ef0c2619fc25187a125ae165c0c688c300da143451046bf86aa15ac2b2946d262914de2db931e836f259c5a78bbd12d2027c0f4800a82f71fec6ba40cf8a6e00fc00887c505de004c00385e31fb6005c3d786c7007e32fc4c28819130624943e28739074e01c44f9870d019e060433184330ab20af403186fb0ef5033e380883d109a32fc4c1892512f223344bf889d0f920fb415283a70d7e002416f810d05e60bc42ea80cf036e05ea386ca3b0e822c7235fccbf12f223343e483ed054a0e9c3808653109a1ffc2e986f517f60b840864013807e004429b83a700e2317438686bf114218ac2d18a1701c217846ab80132425228603880110a6e0e9c01f870d1142262c5f98c7f197d22860088537007e31cca1e489b8b722912386c9d1149a2a6c9208a3e8d7f1c3462e803f17d21ebc59a80628a6f004419582ef00e22b143838537166a4424a31803f06d239145f4453780e22b1488482ef18ba001c2f187af1d16018a25bc939131612da195cac300222b24079c5b91491004e01f87b117d100460798897159a26a4a4687f5002643945658e6f14ca2b0c96e804706564a5c3fa8797064e)))) (q (q (ReplayFast.packedGroup 6 0x4c5a32ec02700520be232dc5e31579187e01f8b2c8b3f13c427489d88b0b1c9c250450d8642281c81b442988624222137c2190db60dc48528ce4814f02ac053400b87c61f6c214884d086209bc784400998260b8c00580090ec111161f186610cb620b221ec3970cba1f243308e36881b0b8435e43458c6a3aa43e242b5837e0a5a150c12b05e5088615088be8377201c5a5406fa65e487200bc017160201bc0dd4211990e0c320d9c90d0d6d06162b68df8812f1c9c20a406f802e2c0451f801716023094574806f1a922bea037c06f15d2128c5818221002e2c0404b818515fa2b1c32c89b30da61e3c0d9821113d21cc439785e10eca41c43c887e3160a1ebca414211812e01bc57484a3160606cc5638397042106ce34a8062832315b43f18c98830b01bc5a441238b0a11ca037c017160252bc091806f0da2293c2da8ae916b629ac166817b8ef219ac3bd406f8442005c5808645160a025ca57806f0c561e3c6b9818512ce4da4a418bbd0f5e2bfc39d8afd041e5084192406f8c8a52bc15a81230c56025c5638017160205ec0d98afb03222acc0378a85218e2bf436c86db15b2301c53541b3802e2c0437086d30dbe29ac57e911f15b1064600b8b01012e2b1c582862b295e05ec3d28b0308222a741ee87c9131a264c40c889d0da2064456c86e50db229ac21e8afc832318aca57817b0da20aac091905282f7025c563801716022c141ee817b153a0cd40c2c0171ae22c020bdc097158e005c5808411156620b44c6896b149e0d343c741238aaa048c0bd8b050eb619220bdc17b14d6025c563801716020d2c39c862b1ae61b6c0c28afc82f7025c563817b156601bc54285330e72005c580862b012e2b1c0bd87c5131a25ac6898ab300de2a1457d8191153a44dc1ab8afd0da642b20c8c01716022bec04b8ac7210e1b4c36f8afd042e2b620bdc19102f606cc54e862b0e72025c56393690f9626344b5840d0da2264c40c889d0aaa0d143d28b03286a10f600b8b010d5a0cd44d98695081e2f6c542440f874e24ec16d8d4c881b005c5808097210e2b1a1a2c0171602025c56387c315fa1d8c1569087002e2c0436c8c2d15b106ce00b8b010f86155439c862b044235cc368819103662bf43b186d30db22bec56c915d219615b42cf80df091a13620d9c207145633f20c8c751295d05ee3e88b050e7218ac00b8b010f8a26344b587ef160608843c7817b15f61b4c206417b802e2c04110878f0cce52bc3ab8afd0db22b647bd8c1482470ae4a2d40978ff605ec00b8b01114a2b6473e8a6b02461b6c5ad8afd19fa062c04b80171602229456c8e7d14d6048c36d8afd0da2526a091c123081e2c0c4528ad90ada1fec0c88a85068a25a400d8ab30366436c16a87810dfa39121a2c0171602064454288a515b239f47608a6a8247005c5808191150a229456c8e7d14d60d1421e878f081e2c0c0c88a8512d2006c559843d002e2c040c88a85114a2b6473e8a6b068a15b43fd817b0e72048c94d8674887b229456c8a4f1cfa29ac00b8b0116b624aa207c017160206444528ad9149e1434495440d90ba2bf2111c2d7044500ce747803301c60f12200c2db1f8106760ae82a1101d05ee0c88a85002e2c042008b03087a05ec535819d15fe187c57e86db0889067621e817b14d6005c580861f15fa1b6c207861f15fa0674206843d02f629ac2008b030ff606445428427002e2c044b4896f12ce006c5b48bbd1566192c58287d92502485c33683d48c971b6c8b8868918ca35dc8218dd702ba22fa30fc19d081a10f40bd8a6b08022c0c3fd8191150a005c58086e7207a1ddc3bc856d0ad60b5456c806d0dca12b455981130c3e3c7a21ec4011606018c0c88a8508022c0c57d843d088b103c4b4801b0421110e05e8324887b005c58086df0dc22b647688a6a881f088400b878f16011036206856d187510361c88401160608843fd801716021ddc3be86d1089627a42f0867e88030674206840103ca10363fd8bcf0c2e15ac4da877c880315ac3fd90b7173a1dd482241e58ff60792108c7af1565067600b8b0103222a1463d83dd03222a1432c8017160208445828401160606742b2946d04862a745598d810036229c4c591ab1f822702202c3fb138106760ce91c6880306748e384010ad62f3a200c51515d2005c580856d1785090e200914484230674207840d186600620cec19d05560644542801716020b5c2b2856d0eea29ac00c8ad9216e100c3728b03095a2aca0cec19d055652ba0f2d0b90f81067622184450cf906463fd8221002e2c040c88b0511422a741218a6b033a2bf436d81f10f1e25bc4b38b69169e079432287d924aa1ce48d18afe83cb0f742028e4b1565067612187fb03222c1445081e50f4e1d4c32582cf250210f421b830104220672325c191160a192c13187a70ea61fec0f28f690efd098e3fd85650ad60064813907b081a0b3c93242438ff6064458282d703ca14cc031874d0486317c2b2924318e9090e0c88b0505ae1d348e3419183ca088400b8b0115f22a7435f82630f1e064416b8243238d064657c81911539098e35f83550ff6005c58086d104c629ac37286db0dc22b6457e8afb1b6a32944d184092629098e00b8b0105ae2f641318afd0a662dba57cc221002e2c0457c898d12d61e3c5a18ae916b629ac52785bd1725) (q (ReplayFast.packedGroup 6 0x1c1ac81531d16439c1718927255e2c1c71382c1085a1d140bb8b72850b00142f18011159204ec10d824502b600fc1f1814901e629b41a486ef03564acc54383690036262c14287cb0c5632ac2d094950b450a16377821b048a00142f18285113a25247b98b86850b1bbc00285e307c6086c122807115d60e5c45a897f070a32fc12487170bc22c2c29085948357086c1ed415ba2123624030414982763e3ca3180608277316c3b5801106be00140388aeb0e122fac5f4803e822b0014a5240f380222942030c0f300c21bec00285e326961e64008800706b20452079c011178d018610d824500e2004473c80111d5a086c008806125ba00142f1824502761e643cb87dd007e05240d588c7131612dc8dd87ad002e056c74d80f3136e29b45648a5111e21cc41cb83e319be18ac43b85a10a1e3f7c4b240f3807e00142f18cf101e62b0a0d5c03f25ba00142f18245002224bc5f981ab244a0f8c93e868118a62b24397882504a318cc40841ab97e600fc00892dd000a178c12280630e221eb45a2801701de056c0d585e710fa216497541ab800a178c340872f007e2fcc398892f18a6005c459801114da2b2497b8da5072e013c2f085f31116165420a847914621a7c29690030c9e059e084838882b72b2c5838a6f14a647648e4414982761e5c3ee8011022b04540a9413b80c200441ac815301da0452030c0112856004400285e300c24a243cb4061800a178c10d82450036262c453878b064e01840a993ad0ee6187a030c0050bc6086c122832b002218a423c80611c4204eca168a5482770c2c10d8245000a00442f1872518fa2b843d3912280c32c245368c7d160d004682a876b00e20044562806115062e3c44b406180221dac0388a69158a29341a480050bc60e5c3ef803f07c626bc030948d0e9a27445778aed02a6005c98389cf0e6222a43a288c9131a1cbc66f887680231dac3fa948d0f2e0c9c0088062823b097ca254011800a178c3b587df007e2e3c5c690e5291a1fd482a80110da21e5c08e81530f5a18a461b801717023f7c5218a8b26222a2479c8a5f13422a0453f85a10e620f8c31587c91c6e20444c985f11032422c43b411d971a1b4482a948d21ca2e3c00285e30ed61f7c01f830b05c60fcc7a68a1717e617843088ba9094e47c400285e305c61ed443e91f325d6299434081f118062ec208ac30b254e00fc10d80050bc60b8c1f98f4d17e60c2c50b85e125d6510410d8245000a21f42f140ed8f4e03b43cf824481db4d2c03140db808e3dba067c1ab050900866088250800b0e8c722802101da00145e094231451001607680210f62036c3d780cf291a086c3d58087000903b6a4680ed00422f1a002c245007e00149208af115de29a456b8f530dba359a076c02101b6033c07694230fd609140388a830f56004a076cddb064e00843d8801701b61ebc06781530f4a4394122941500e226bc5788aef14d22bac56287ab007e49349208dd9142a1cb46a3898b0f0e0b9417383ab11de167c2e8402181da3db4249859912c6033c46187ab0f62008482c90e11b52195c00c90db04b20eec0ed82b1071d0086076849312c6166446187b10f4a3db401087af011a107c08a85a317de05ac08e4115811a1ec43d285990f5e033c61f8115023b10ec13386a905fe0e3a08ad11b21b503b606d80cf01da3a2c93a80f1011e05bc8da40ed81da036c3d780cf022a48cc85a8f9b0b32165c08e80670c1e052430a87ab14620244133838f08461bec3c984410f31047608a92331a4601b495e811524661ec4067811d0df61e643f6836917e2056a08ed4230e062e340ad411581b6168c2d285511d161312076c0db01da02ec05e8f9b22e503b609d87b102ce4f640b585a281b7047406d852301da19ac3748f0f0d4a126c4948707071e04549d7862328a2165a08ac0ed01b6148c335811d0dd21a944948f0f09261c1c1c787a50f261ec408a86f68e0f322c20f93908def059c05d85a3291e056a335c7af0cd503b63d780ed0cd7018c1d140ed8a4604743748f0f0d4a126c716828d21f20f0407685968a471e941edc0610489092e6a1806281b7508c3d5879d171e047437b80cf01b62ff464587b11902259400c849327ba324c06a8110823b047403883a2823b0e8c3d587b504962b143d88017019e054c01f882b15d65054644898b17e6047465f8a8284970f6c56b87f7043609143d78b9f0495114e4488fbe87b71fdc72f435d8a461c8a067c7b1019d06ce0318244819f1eac06740ed82920f6a067c3a30cd603b4067835d07fe423462484531c8a376c0d981ad01de507c24d90f9071e4f6409dc13b027a165a0d9c0cf06ba19ac7228ddb01da20ac8468ddf08a6084c048808d1462507a067ce450f5e1ed441580ed002e19ac37d8707019e1b1c5858b090d1200fc5288adb159226dc6308c5d1fb62a1c53683a7057e286440b87bd113a344c8758f3703651c1e37d84991bb6444c271856912c9033e00b85e70df603b463080cf13162fcc7c18cbf0655033e37d8c61007e005c31785e701da033c50940ed8f6a19ac72286e91a6e03b4351466b8f5e1eac3d282450f6219ac21387070e9b01c43fa8b8f186e00445414707807e09140389415248200fc0388bc70f3a1c1c9268c6120fa351a335c7a5048a01c456289b100c5198616e810911a2) (ReplayFast.packedGroup 6 0x511c415475f8fc64a022d5ca050ebe1f5c2d5454d8a9a14024d6c7a7135a2a243cf8d64935b0e244d68a831a9226d67938a8093671a2414a916e93631a2439e8bb683af1bfc16993af0ef226c40eb93c893630acc13549ad8c760e22173c8ef2822256c173859f02b11dae54383890b5a16dc3b549a3881641ec4f780190e7203bc82593f70b5126763ac89ee80a34874028499985de0d1c3f5801b14b525962b88f67204925562d0864302b51f7616e91f68a3f147c53f402d8dae00b2000c2df000105663c381588d731bcc35c46c18de21b02312c7dd215517062e086248f6717043d946578b82195a313c5c10c4d18862e086208a1717049ec401f8b82007a284c5c10a1514162e085088a031704282411f8b82047a00bc501002d182e30580168c1b183400b44fd89fa005a328c651002d190632080168c7b18f400b46098c12005a303c607002d181630280168c07180c00b464d8c9a005a27cc4f9002d1e8e3d180168f631ec400b47ad8f5a005a200c6d7184d0f961f489da805b00341f24001800200b20a1c7e302850cbe19784008d730d8435c46c180d61b02412c72f104924ee2f38e3091371c2c44d433386664c2a21cc361087124ae5e68ec280a70b74029492780d2386a478cfa7083d22969f083a28d6b1ad419e48a18f3a277244bc6ff27b921960358b98818b009c062485d8dfa27d223ec02b08f9070e01481c290b352bc8ef44bb8de212ea3f3c7e3114103a63f380e8909b0d5491848498da24ee201ec91b007920ae78d841e8ffb1d4c86347f98c3630723fbc4c727151fd69eb84848fdb4bc41b347eba5ea196a3f0cdeb07111f7e75d84408fbb498430f47d1a21611023d4d06b083d1e76719861e8f3325dc1b247979c7212da141c47122f503ae075845282c7058c14147939dce12da3c5c7a124f1177e2ef80168c7f18fc53f834d14851dae5418d491501067e0cf8f3c8ecb1e3c3b0c6d3201109be1558324820727dc081898a800b00141374751800a3aaa3a6c00514411c3e00289f08e1300144f54707800a493a057c005015d1c0e00289d68077001401d46fb800a3ee237bc00523d51bbe00291988dd300145f1466b800a3802314c0051a89188e002934e89030014240460f800a424a2f2c0052609178e00288648bbb00148c04587800a4ae22c2c00523a9159e00285dc8a7700147d04523800a4812290c00521e913a60028a2689cf00147ce400f800a003a26ec005193d0dbe002836e86e300141b844b7800a29d2242c005161911b600289c688a700145684441800a2c921b5c00506d50db6002836c887700145534423800a1ff220fc00516550f6e0028ae2874700145794389800a2a3a1b4c00514b10d9e0028b1e86cb001458b435f800a1c3a0acc5d10bae05647f543599522179c543432b81ae11cc80c859885db15e42b882db120a06e43ff8891141e06040c1884885cb09f4a5a42b1800a2cac55f8b1927a229da08dc00502350a166188427050a2afc58c8a7712922a42142cbf30f52005c79c8bb9156a12145434245800a2c345958abd220e2962113c005221a2a9c9f98ad0843700144d641b3800a463a0d5c56709b9056e002846c82a717fc4aa4117869a297208ad447038e1d6c00c40f38c8a0d6c16b840b198241ec0e388e8816702cc27884e905d903b600289c7157a2c9408581050b3d021e3ff858480e32c448df861e80c33c4c3914011878e161a002c0111a0e001201fc99d0f8100160028d2b0021001600887f70f26004401f87a913a237dc00285e300c2180c0034061a7f200fe038803f2402018201fc0111afa00140388659010e00fc0a9801700c2131c00885e3283e285c7448a390a524c9424f8e830436091486e90a0810f018426380110fc22f2c3c9941f142e4d2c51a407194461e2c0388aeb010e03b430f4087802235f400285e302a60fcc9598a8700c2131c0088a51283e285c1968e890b2603845ab830f1d06229c455801b16d209143d0937a80e3288c043807115dd021e0088061098e01c4a468df725ba288c52680050bc61dac541801b10f20e7416e87df007e00443fc801700c2109ca468df713be2bb453489992576011c1a1853b1132089c0a988cf03d63e144a5845280e300443fc8061098e1e4c7f78a17283e184451a8493241d0186008808701da004401f8d0700221fdc00285e315020184008879706ce000a030c011000a178c3b58fef1eea054c6b18a8114960fcc19684e68027202c0bb40118026362400285e3022e0044003803f0436091403880050bc6045c079806115062b1400d88c71efe2932030c013281e00fc002821b17d20912009c0050436091408b80f300c200fc08a8c5d02a6358c11a92af0026356208ac01100c2045c08a4061a2122fac3848060822f315c08b41498f52005a08bc1170356018208bc15b022e0d646ed411782b6004410d8e8b022e05220adc15b043606ca0a4c245029201c49b9415b850a305c0d582b10436056c3d680051e92004401f82450bc6054c17192a701e6005c3178b5313f6433c59b42b1850a0d64a31428583560a1462d8060850b06ac1b2806082ef278c2f285d4829309140388011000a178c928927682771e7c30f40f3829203cc0088ac9027629b41a489b7000a178c10d824500e20e5c575815b007e0f8c1428b0900c2))) (q (q (ReplayFast.packedGroup 6 0x10ec11a8d9d0b92127c44c8471169e27f20b2c0131a9206cc25187ef0c2614542b685950cfe165c0a2849502ca2e740c744d5a0f6267400c915101de084c26f85a8899f352437f82d713da1a8a254c10502122f42102c6ed0eae081416686cd0ef60a0c351447b8dfe324a226c5ff0e0623ac66842fd96c6157214ec2fd0d49008614e802087eb0ffc50543838dda384a1c0cd4304350dde3d2841e820f041c82143758932165488089631a7a136c03585c083071b443738182843f1d446a3401386d2004c1b284850b5e0e8c108cd490435077e59d81db03b2074c64d83551a7a2efc60c8fa30a5248cc35186e70a19065e3c3862f1cd61f120c1cd7706cd05de328864d003100fe2b887a2802700fc00941678d06093c0dc81f3107103b61a18368807f15f40ad40318fe20f1c8408b3b0f821ae43d181470c4201ac06e81de80271f5c34a81b308820e8c07687f10f4a196c1c180310f82368416a8013015e0b741c48355007d004e34a80ed074606cc3f884410fae0e0c01887c11b420b542f087a50cb61e8c26e861f0e521c9c341848508da059c1c4803f064e0d5421d83f302ee1f344c6898b116623bc4a0801311a21c74430417787e60b543f8873903061de445386c10421059e34a81b301da1fc422087d7070600c43e085e107461e9432d87a309ba187c394872708da059c1cd841502ee1d0438b84a9100e1e6c489810911760e320bbc7f10f82368416a861b02ee1bcc5c8922882ef11b43d2865b0736128417787f10f82368416a85e10f461374220861f0d06065c0bb88b7116625144c5872109de2eaa0cbc7a3049e0dd43ff8eee82ef196c220817709de2de44a3894511da263c2ea83770f9905de23684a1082a196c22086950f360e3408581090c9e0a4459881970ffe167c5bc946f0ba1059e3f887c11b420b5430d85e10f4a196c3d184dd0c3e1ca43938683090a11b40bb821f096e06fc1c082f1113e22644a288b1119a004c277871d02cd0e06193845507ba133a10fc61f08da2dac26741778e821c5c254946902cd00c61d187a50cb61e8c26e87f10c3e1ca4393848508da0e443df83c707120b741c087390e821c5c0b388b911da00c47d484b682cf0e2c1c281050f3500c60df87150e2e1d0c3a082dd0e521c9c34184a90bd210c420a879b0d16059c08488b502ee22740188853043e40aa1c0c2dd0746187c39487270d0611b426783f507e60fdc5c8843b07b6426c25b81bf0dc600c41c088b5121e1352018c931113a1a7c01882f687030b7408283810b1e0bec4208721128622746bc82f706863f921c1c69503660e8c07687a50cb61e8c26e84410fae187c39487270d06121423683670ea20e0c2268391078e2f3c1c482dd08f610ec26783dd07ea0fdc2b0881311a223b44a18fb705f61c841c085d88ac31ca4393868308da15dc2bc87f907b61b542b089391e46265c0f383c9196212da2b0c8ef128215842e785c70025158647788b309ab0e2c38e824f02ed133e3e68eef131615dc4598387144a0e1223dd1c107e6262c777847b11663b4c2bc841516b20e12226c61f06ce1e9432d84dd0fe21a5422087c10c3a368430d82d5089a023c0469485193a38d463786d10ade13543858599096e2dfc21d884d18522cc2226c7f10f82368416a861d0d2a11340488e2b099e00fc1ad90c306bd133e4dc8ee0889b1fc43e08da10c3618741b387a50cb6137434a8019089a0b542d185a1099e12dc36b8b7f087651b477044cf803241bc61584cf2925113616a87f1245215bc1af877d1b06325c159823910c90e0e34a81b3074603b43d187f10fae0e0c3e08da105aa4ab4796865687071a540d983a301da1e8c3eb861f0ea20d9c3d2865b09ba1fc4220848508da0e445e787f907b61b542268657011a05bca4281710ac2371411b843b23820fcc4c6898b08f60e0a2b0c3670c3e110425b835f16fe38d421d8447063d113695685610aaa0b5c1af844c81db1a540d980ed0f4517261c4843b046a42a2076c695036603b42b3c7a50cb5139e3ff84a0885f2e4410d437b8712159c2738c47096d03b624287d70c3e114c4e387d70c3e114c1f1848508821ca4393846d01da060e47788b30c5e1d043a187170e2a12a42f484310d1604242ec8787071903b64a088ef0fae187c22983e3090a18bc22087290e4e1a0c23687cb1326206407687210026093412785e902ee150c1bd889306d239440c18349085d03b647788b30fae187c22983e3090a18bc22087290d0611b438e88611f6e03b42e4838d05d60ba42cf40ed890a187c317845307c622cc43088ef06e6174c0768eee90c31e1c2e7838c80271c842e8824f0aee004a254c7410e861c542ea8109020a02620b3c71702ce201a23dc8ef11663edc08293bc8707250447788b30e521a0c23d878705d60ba42cf87210706176223dc7270e5212842188683070a0e1c38e824d049e042440587ff0d1611ec2548860938f262c67847d78d2a1e7c0d940ed8cb60ba407647d391de1f4c27885d08fa723bc47a890905d2202a20bc5ed1a4d0c6e18d875b0eb21f4c6998018863726b4037831b22a21f5c3f19447140a105c2b286988faf1e7c3d38063105501be4f783550fca1f9c037431b8f4e1e7c031831b0c8a20aa18dc79f138e1f5c502831b1919271e4e3831b0b45271ea23821a8faf) (ReplayFast.packedGroup 6 0xf6c2b68101242e1d6400c818b172906ee39e873f0e2a12a488b4199888203d420f872b0e5a02bc32d8165074610ec236861f07e606ec2f68199131a046c1d08b4b13ee304c4f387430c72193a11ac0a90b2106ee30f80f5083e06cc06280130ff602bc32d81650876110431e81bb049a0d9c3a8838d0536040491e8234871b1a8c36886ff244212da14dc63d049a02bc21d91f5046909d619b8368846b0d9c31e865b0c3e11041b482350c0a486c2ef423587e601b444b84b7046a2ec2126c7fb0dce34fc10b903d0316408c44b8ca9093906ee009863d018a1fec0dd4235914e22ac00d8b690712060c9b041bb831a182433c413b88ea156a07ac0af0cb605941d1843b088203d41b286fb0f4604ec2b881ba82770fcc09d41bb91a226343c488bb0e521c9c2368235071a0e140938109082a1e7c0dd861e846b08d409d40f581ea0da211ac8d1131a093207ac65b08760314009879f0c3e0fcc3da87a30d2a02bc0b283a3088211b407a823504da0a0413a8d9f070a51ac45a8389113a2cfa07ac013018a0a6c32d843b0f3e187c1f9816507461fec3d18571015e143c28e851b173a2f3c6cf81d7096e0cdc5a5898d11fe22a407a859085371e7c30f87390ea21b9c85b424d8e2e2d2a11ac5710e6e17bc0828199116a243c1c6871d0bad07be91985a2833315c479988d10d221c6c38c880b28e1046e45a898d03dd031608d8235071210ec32d845307be05941d18441018a06cc20f86950036231c4c58199029215c400d88a70e5a1a541c9843b07be11b482b81e70ffa0d9c2f2868903e64b6c3ee8899019a124c6814199883e114c21d846d0c3e09ec821889d081d03163d1865b08a6046c1c48393046a10ec1ef80af02ca0e8c220846d0ae2066412683670d121d3438486610fba23447ac89391132033445a81f503e6280c1c281b104fe1c5c14d87270d3a031420a86b7095e193a14dcbd306c909360cc821902ca0e8c2b8865b08a6046c1c48393046a10ec1ef80af088211b4356879f0c3e093472c92db11a23d644c58899116a280c1c2827f05361c9c0f7424d8cb6114c08d8389072610ec1ef80af08821bec38d8f1f070a06c49f688b4833305941d185710cb6114c08d8389072610ec1ef80af088212dc0cc824d06ce3c7c0d88a03113222c49f792da849b1a247c64199896e0e8c2b8865b08a60e4c21d83650df6388a08dc43b0cb6114c1ef80af02ca0e8c009844108da06640d983650df61fbc3cf87a30e4e1ca430f857111a2233c45a898d125a23ec0f783910f8217846cf824d096e046c29081b1051236bc6db83da849b0e8c16981d5185a0c1c2408d0a83df0e1c1c28109020a1c5c12684150f9a18dc32741998cb605941d1844103323c7c0f78533096d06660ec84b70cb605941d18441033207be21d845307be0d9c2f286891f1a22a42b8898d0292410c30f41998026066410b83da838b18f42d14199898e18a40b2c013094606640b286e723723c7a0b2c19903de128c0098165015e07140ed81d321b63db423941c58a6614841dd83bd18a905962208199002610ec25181ef07a2107c229816507b6071432d83970a6610ec1ef8367096e25f42f286dd03e2229c6f28b6c838b0d9c22983db087614cc25b897d0dba07c43d583670876110430f85870ea22db20ccc441002610ec25181ef07a2107c395872d08a61a5423683890b0a08d416d81990c3e05243f187ab0cb60f4c1ef801b114e137c68181b11e3e0d9c2f28d8d096e07cc37f81d7038a1444036886d0242150a26fc65b08da22644588387070a041438d824f10ce1ffc384419988760b6c396869508da0fa419e887b123a09ec0d8819911523c7c1b38cef16ca04ac249c1c510d6219a1e8c4530f3e184c28a87a50c3e16547e1849b07a205147b188971e3e1a941c484b706ce1b44960432d8c26449c5ce41ef8946004c0f7806900d644a20f7c4a303de004c21d83691a7e0d9c220859912c603044ff8ff507122f7416d832d0c3e1aa4351889703621b4425b82f5170a35da0f7c4a30936004c3fd816509be07bc30f84ef186603a424980190d421d6c3bc44ef8ff60b5416790db00da19240c6867889271fec61980e90bc60064738845928f21f620f7c49b09de0d9c3fd83db087611043e187510926158425b86dd03e235dc49f8b69115a263c352856f0b9201b414781ef0b2647bc1c486c505b62d941ee836d08a907be3fd85c703160da419b809f0cb609645cb80190ece07ba2e4c18d0c2a171e22c867907ba20022b7c7fb05aa1dd486d8c55031a19fa2b0c7fb0dfe0b5c6ba804d1c6a0adc12044938f86126c3fd86a109260b5c6ba88971c6a0ae46fa44938d4206c43e183670936124c3fd843b088212dc36e81f11aee24fc44085610ef238d415c845908aa063497c836c8ac30af416a822500da0c9c92b86c489df126c3fd86e7207a062c277861521b6225c97c82d506da1172277d03d03161feca4d867889bf004c251816509be187c322855109de16822a8c6e71e6913be63387591ea9137e24d86eb083e409c1c490f90cb6006c4c588a7087627dc3158d6b071210ec74784dd865a0da2251c165002606cc309851509462e742b594250b2a113c2a894af18ce1d5c5e244a38f3e187c28a86130b2a1e9430987ef0b2e030425184db924e3d8a251c65b0722)) (q (ReplayFast.packedGroup 6 0x26e00e80130ff619e2020c013008200743fd867506d215b414d4041808215f400987fb014e178404d86071b3e15c416a80bb01e619cc1b481e502ca1154193835b06aa12dc1c480cb0c521bf41b281bf09060b742b34165831651b45bd857d12a903ce009809b1b3e0b540538041003a1fec22c938728d902ee3fd87811c5619cc05d409b808215f400e80130ff6029c0d980f301361b9c81e946d0316282c22b835503161b9c3fd891b01de32ac6d38cad11ca1aaa079c0f30179052e302860900d903ce0d9801d0026029c37e87fb0ada1e041678e7d0096040407983168083007400987fb008234bc0d980bd0ada1bf43c0844b0cf902f62be86288083029c2be801d00261fec0a58199017a246c4fc8409031603bc020867b17c2369c655856b11ca228a05ec1990296007400987fb014e03cc0b280bd06b60b5c73e804d17da38d20b2c407086e38d205ec199014e004c3fd80bd0eee1de42b282cf088e005600a8018817b004c053857d0296060c17784b7003a03cc30f875106ce06641c887fb290a05bc16782b70f0232e405e83690ada2e7432d80cb06860f6c20f82dd05e61b7400d889902ca262c45886f725c105be00e801302de0062079c7fb08161f6408a907b01e639c40d4904a8333052c2be86fd0c51059625b82dd1cea227c4a28b6908820d9c34483db02ca15c42ba857309aa26c48b8861f0ea211320c1c7fb07120d5435f8ba1224203140d4416f8ff63d1a0b2c0cb06861f720a5c01d00261fec0d98ea7179d026e00985650ff61d5485c87770dce06ca00ec013014e007404d81b2817751b422c409b8ff652bc20382cf20de026c5ce87c10ad61e0491580c506be0c742249060803b004c053801d0ff652bc20382cf01362e743e0856b018a02ec18e409b8cd21efc22c40238ff615b437e8db50f02026c5ce401d80261fec053814b011a101c08a801300461bf40a5863d0c52059400e87b282cb18f416387b2829752bc009402380261fec053844100460d9c1a8946d02961ce439d817b0c3e0b3c3af414b814e004c3fd835128da110420f802306ce1a24395872d0c5611b43238019059e1e043bc83690ada1afc332866d0eb60f6c1c4801d059645b422c861f0cb612dc193839100361b7449c898b234633b44d887cd09560fdc3cd863d0792031c2bc87dc80471fec81e896d031605bc5f08da7004623943524023840e008a00ec01d0f61044e3fd8222803b029c009801d21f215ac3fd80bd018a52bc33a40c5859e0adc3be40bda1f2423405dc44910e1007e373903c803b004c05387a503660ffc3fd801d08b206340c5801f0a160e3c12e826102c9007e1ff87fb08aa11640c5818d0176007c8e3856b00da096415d83190cda168a00fc09114360acc192838f003e02f205dc7fb172e00642a48540803b004c05387a5036602ec16b82d5059e031400e81dd0d4a1dd40c1401d818a063416780bb07fe066400c8113071e052c067801d0ade1a920ccc565030752bc97d40c581760b5c16782d507fe1fec036856b018a05941c7850b02d64fd20b2c06d1b6a033c62a8628818b07741338f1f0d520e3c1098491088502ee1ff87fb06aa0ed45fc883508ae115418181db03a6062c1678267071e1ec400f80ba814f031405387b081eb011c19b8228814f03141bb8165074615c406283730876004c220846d00c61cb42f680f50c3e06ec25b80a70ff606ac4f3884b030606640c6818b207a0d9c0f882e7127233942ae86dd094e0f6c2b6878109b20b549a14199888210ec0b280c506e60e8c2b880630e5a17b407a861f037612dc0d5846d13ce212c0c180a7002608141b483a303320a6e2d983da83331fec2b6878105aa40f40cc840321f201b422b811306da0a7484c8958840b110421d83730ae217b430f84b703061fec236836707be07c417390f912720f5467286dd07b60404a008762830711b4373818306ce0b9c49c41ab81ea029c00981bb02ca0e8c0318121040a0a6c03681ab07be1bf41e843df8ad61fec3c08777059e521400c85550aa6408c26c83d187b60e362d98368835715ac3fd818b009618a437e849702021e040d582cf0aa6006214dc7fb05aa18a4126c56d1a7108160908013014e1fec03180c50dce40f40c582050e1a01b2102c0a70026018c0ccc6e7207a062c3fd8d3f2936408a053c1bb01ea187c0b283a30bda11040318571018a0dcc23684530b0e25f405387510e2a34fc23c819913ce429c1d5897f194e23fc095859083331d0c40389950c72461a053c58708a6187c2f6872d0ae210ec236819901061f1c1b383ab131a262c69f89e711fe22a4477941108f2212c2c880a70b3e22f20ddc0f50c3e018c0b283a30ae2031421d8013088211b437f81bb0ea21c4c8b1820519160e2400c882f049a114a0ddc0630dfe03d430f8165074617b406280130376458c1028c8b003209342c385850105093637f87fb05ae062c65c8e648377018c37f80f502ca0e8c2f68571018a0dcc009844106ce06643fd82d71cfa32e471a90f907aa15840c693da8333187c396843b08da114c2c380830f8e0eac4c589e710960b9a07ac7ab018b05941d1843b00261104236865b015e031407a81b3083e06640a485510ae20d9c34488cf11a6226447681bb049a14cc1c48dcd06d109361d181490ae21fec25b8be70dba) (ReplayFast.packedGroup 6 0x2634083cd4101931ec432d40b386d202cc1b48c950b42006425c829a8167107c30f84530bda49a4395872d0d1211b414880b30c6e03240aa82fc8167107c2f685710c3e114c185846d1bae3a34374898d13160e9c68988ef0ba2242408380b2835705cc20f836708a60c2c220846d0c561914a57863d0c3e1d446eb898d1316344c5f988ef03520e8c3a685710bda2d8437789090ba21044059947503420a9c15991a30da205ea0d4c63d0c8652bc32386451a92165c2ca8f6d18ce48d410487b323a6074c44441998dfe35044c5801b17b60e220c4c5330ada4d4a0b9c7ef08821f043cf861f0ea205cc64a91330cf105ce3cf861f08a61e9432d83e306ce18ac3e6898b02e6060e321817082e71fbc3d187a50cb61f043a682dd07123d8c1e7856b1dad046e01080130366046c32185650fde19d208dc0210366004c3f787c1014e1e7c01f801d02e600643b1811b1ec60f342b5877d0eee0b6411d8233120205b418e411b807e004c00e81b3004205c400981b30f3e187c01087ef08820d9439487270f820074229811b0f4a367208dc3910782046a0b9c03f014e004c0d980210fde1f041b2801d088205cc0c184810312066410187ef1ec60d5c2b58d83063906663f7879f0c3e1f041c887290e4e114c3d2811b86d20e2432d82dd07c60e8c2368cbd113a046c3d141898fde0d941b38453096e0d7c2ed83c11ec6196c63e838883071fbc2b6808d0f8244cc33f4173802606cc01f8021003a05c63f787c11f8616540a2816f18ce04a42b684d1258d05be7e181450fde169426d8ff4817b0a0c69f40b98dce325467e8c471e5600642b2912d0ef500fe01f81b3014e004c05bcc9501e5010600c8cfd1f5d00fe009803f0746029c00e80210fde1f040208b91192a006467e80f3041e45340d7403f807e008400987ef0f82029c356801d016e0efc14683cd0516196c78f838906ca1bec05c84b709d230b4379804d048102e672e8452816f004c05b856d017902de01080130fde029c05b877d0f0233f4361945d0cf605c451540b7802600743f780210f82010405b82cd28c2006205bc013003a1fbc01080a726fa0b643b48d83041e19d48ab8fae808302442b287550efa1ddc14586f305b100860098041004202dc00e86130fde04f431440b78026190c0204021802601042b2801d014e06cc05b8643004102de04887550dce454c3bd8a1105b1008605c801d083e06cc30f80410122023c22980a700261104236836702de008430190db0b42216425393af0da21ecc9b88ced016e0fac68987bd0711008601083db071a0e8a083c1a105f9008622083670d1202e430f8751083e1cac396801d0366004c02085650a5a178422980a708da35241d186ef020e1ec42f086ef07461bf4296809100ce15c4468802110ba0b643bd855300961382010c41f0c3e114c93483890b0a32fc17082df0dd2020c4c0863907d62514010870309e21c820b7c08f11b104f60478184820f25fc4c681068173004c02085650122007405381490fc61e7c3ac81b325021ddc37f82730f9e019a020c5e1003a029c00980410cce199405c86030c26184486d81b30a0a107c315845308821914a5786470c3e0b24079877d0f020d9c3a882b3056e1b443448dd7131a262c6898bf30d6e32fc253838908ee169494880de8173004c02086650cce18ac2f0801d08a6029c220846d074618f432294af0c8e15c430f8d8302e6367c30b826d05921df43c0873919fa0acc15b83670d120c7405c83650e4e05ba05cc6ff0dfa06a41b880b9027905ce6c1861f003a029c22081b3083e03cc1b387511bae1bbc4c59475056645a20b7c7a50cb60f8c3e98ec680cf01ac0338626808305bc00e80a7002601040d98c9502e501060b780a70026010475a8013003a02340b9c7ef1bf215b4314413d9ec64dd2020c0a702de0e8c2f0801d08a6004c220841f0e5a1cac0c1814b027a0064079829100820d9c30f86890ea21bbc307836903120acc15385a1094e05cc0cc86710ef106262368b63031106a6948924506e1066634482910e561cb41d1846d02e6062415993b6831349a434485710e561cb40c4855d019246a43e240c98e5a18dc31c80810c9e222c4f38f210756429c064817d1302260c41989450b9a1c820c4c5711272055431b947482e711b436886fd0d6e0f6c0aa8637102104f600980a7003a05bc0c1814b083e17842298441011a03bc0cc813d0c4e14a40b98a050d521a8c8258237035105ce1b3841f0882187c3a886ef0c1e0c9418f81e702e61ee44bf8d131bde15720b9c58506ae06a4354413d829a17842368121031204f44f381730c1e106432d861f100e49a20ccc0a701de05340b78013003a107c2f08453088211b40cc8121031204f44f3817307ba183c2d5865b0c3e0e5c403808283331b9c0c1814b2682189a0c1c5e100d6019c3138c950292187c07987510f621bba0b7c0a70026184c30a90db036635242d08c95013603ce37389f8813713146338b390b32076c4614041940a09e200ec0a70026007402083a30136184c0d980f302cb352430a86111412168c2d08c951fea007c7b040f3802601041d1809b21b600743fd856516ea31ba04dc013013606343fd80410746007407992d7134903ce009809b03161fec02083a3003a41c40d9801f0b4219d47b685650989))))) (q (q (q (ReplayFast.packedGroup 6 0x1b646168ad685270d2c73040b981723c7a079c00322fe1e943d18293000603cc15982b70b6a29543698a52856f15c46bf85b5056e0b1c4b482bb151a396455d42c78c7e1e3a15dc73b12ce2ef46a08a46856f2a2c3f68ab9279e1e3a159caed15de2a0c92686d302d2354496c40f38f4a0a4c08487ef000603cc15990f327aa15b464a86991b0644aa159c5b5192a3c645298a55148e15b40c283e30d3218ac3218a570e764dc46b990d9094e0c9c4ae81e70b4a0c7438582cd11b61dfa079caed15de493436992d9131a25ac079878e854316c454041098f42004c3d08108853b2ef45a78cdf05073f0440641098212068e00192a282130a4c3d187a51e92000c150828302122a6c5528aa30ae21a24821898d12d623443c78d630db614cc530410981d60a8414182930f461e947a487ef0cb2000c14e8d6303461e3c36881090ae216c41558e271b56263444e88d10d621a949ef8ab885571ce4080931e821326bc5788ab115de2a0c92691dd07263c345be8e27131a33bc0828109021607cc0dd885a834725a44b381a318622ef437f8dab0d4a4b9c7649320853b0a8414182930f461e94001853303461e3c36893612285068e7a4896912ce0a745de8b4f0f0a337c6d58c1324ce0c347e092e713e600240d186532626038c34786bc85430a4c3d28f4905422a845528aa30da633ec82142a185420cd407542a1852635fc3d28f4900061e8c14e88a50b6a15c48598a46853b3d244b48967177a47746d5857126064b9a149c003042e18a2141c0b30a664a9a13cc78f1ae625a44b789670c6e18e44ad8b69177a0b7c6729431176905c60b8845284af18dc29a85d084430574110423d8c7a16820d2c3710029054e25e93a7295e2d22079c34d149902fe0a9874880071e84001801281230b741cd82a080071e7c04880f3017e08f453f8ad50f4a2ab40018257034a2b0a12bc23d01e650fa11ec0bf1a921e9411e825701e61e8c76580bf012203cc31f82791132259c3c792830da23a746644279812203cc05f82790c5e2ef43c542798c7e4acc55a87f50726000c3c786ff12d230c474e82f084e70b7c206423d847a02fa12bc09101e602fc6a18bfd0dce32143d29283000e0e0c64988971b42149a11ec09101e61daa0d7c109266d06b625784eb10bd060e16e87ff1016221c7b284a082df129c5af40bf8f3e02fa04bc6a7012d02fe05f80f300e102fe3d280f3012202fc22983890cb612141f187a30c5e1f244c988191efe0da205fc0f31c9a0244079816f0f4a1e8c0c187e10c7e15f405f81ad131a262c4c9889d116620645d685bb148e0b741f183931992479c95f82f3070a066c08582931fca20ec44186a71da6400a0d6c09101e605bc3d287a3030602fc3e289fb0e7206b43d08282835b2e9c5a484bd01de33dc663865701be012c4c440bf8c7e4acc55a8a87017e0e4c416898d1d02264a0c1c63f0c5618bc5a492b315922c1c55a8a87017e2c2436986810f1e25a445988f50b96479a0b8c33f06d105be079821a82d743c439a413f91ee1a2a05fc0bf159103ce09f86130fde3f0c64a816f02d6432407981830cf105be309891b218a05c20b5c6130b2a1fbc0d7847102de14520b4c3410a3d04fe30981690fde15b476b867f027e165a0b4c7ef0c2602447e1892702d21f040a28e2d1dae312c78f856522b505a630985950fde06bc2389424817f2c441f18ab4812302440b48f6281231e843cf827901223f0c6a481ad0c1a36842cc848b060e0a740e780df0b4a168c05f84b902d6195a0d6c0910b2d03663698b1a812309e4102823d01b21fe403685151a9206b43068091261e2e449e58967177a1e9412b9416812306b430682790a2a352406c87f900da081411e8b910f4a1eec04893cb12ce2ef45a7827325d902465c881d50e160b4c9e48e350ef238bc048426b8ec21e62048c0d704d612d4048808d21be195c2d341ad84f214546a480d90ff201b4102823d0f4a1e8c0d6930f17224f2c4b38bbd00e2095e14191fb161506b606c82790b2a1fe40368123039e3d6c290870b05a64f240d682570482135c269877b1dd21682153c7870bad0a7618381cf060e075438342838c5e49e213cc515043509ce7a48be50d8e36aa133cbff00d908f6139816984ce1fe410d411f839608f2034c069145a166c24780df12c202fc0b4811e84e708141938f6306060c0406c806d03aa2572133c6130fde45043f78926847b07fc40d8321047a05b4155842084c3184c0098b9d00d201ac0948fc484b318c4345423f811e2d3211dc78706fe174a11bc58f122d08ce302814b204e0b541d6845c845308f411f870b0099088e88280d6843b0fe43a381f517ed084e7858e531cfe3312107c01b216108262f687ac840b1e8400941e58f4e004a0ddc7ff1fe21af20d5c65b03331ebc00941738f5e196a0aac7ad002502ce05990bf09ba0e22059d0bf0875029e1db83b9225100fe06b92df2522095c8944015a5160052010c705192616946e980de8027029c0098441003a008401f811b02e6107c39681ab020e0e8c05987e3192a4e7c08a85651409041e6a48597192a3db42d090c921f61312059c441014e00742298021007e0d9c08d801302e6107c39681ab06d2187c3a880b302aa344c083899310322d8c2ae80c919da0e5c1f18199096e0d2410e842a82ab) (q (ReplayFast.packedGroup 6 0xebc2fe80cd17f501260248aed01ba2bbc54182c700061b4c0b18af48093032c3d380488197032c7e340ff8f5e2ada065c6290c7603740fb80b3004a03fc87986d314aa2c8c4df8aa3019621ec73e8acc81ff009495080ff0f1e25a44b78967125e2fcc5b48bbd169e31c439883fd235616d414f8a5483ef4a8401281f70da64d720fbc30b01fe18fc73e82aa81ff1e3c4b4896f12ce25ac4978bf310862da45de8c710e620ff407f85b514aa29043408c650e5e424482f881f10ea29240fb8ce31da1077e2b690710cfe19bca5741a38ff60b5c1ad83190452517c1018519238d059e00191ae82c71e3c4b4872500362bc43d78ab081ff1b840df882112d224bc5f98c3110861cc41fe872f27f6105423e8c3c81fb0cbc15a8a6081bb03741d1836901fa3c4414d40fd8026037607e80dd0006456207ec04901bb3c44314404980c600960018804804718f45a4401187720b82001c011004a068c01280110006008c31440258f42004c0088025055a03fc01887a5238a004401287a10f3e012406e866b241a03f42da8a5d148a257c52a40fd95ee2a6c4af8aee81bb186400180ff03be326c1aa86bf28da03747d1912521721d5481b404980220964012c205002200943d287a101fe1e7c07e8a6f162a2c6c55b8a5300922a844af8b13172226f207ec0ff004a000c00882ab0f461e7c3d087f30c261e9407e8597009203042ca8d6308f2058c53c8a73133e298c5208a6107e609e42bb8167114e262c5c4809f1872038401985bd0b4a29c425e8a6682cf30c43948ccd02ce1f020b1c0030f421b840df82f5113e24cc34f868304c103f607f80250f3e1e843d280fd06962e444da40fd8022012630980030b2a165c96b87f30f822e741e587f9083a2694625844902c6190c6218c66804b1e8400987a3004a01243cf8af6809316d43cf8a5c804b03fc01892ef0092009205cc1bf0d0624bc61887290d3e35e417a847f073628349724049a41a1e941858d6301fe012c0598011007a0c5c558895f0c522544577403d8c762a0a012c0ff004a00c68008a68804b48343d280ff055600945268a4314a6291c16e8316804b1e947da80ff0556012c0088003084e1b8431485b5007a26bc5418ab125762bbc16e80250af215dc018892d126a40d44408bd512963c0c17a889101fa3efa018c2dd098e1a0c34f84790e4e310402484a711aa33b4353893f049e07ac41c402595620b7457786830172233c49c892d19da1a7c2538479188100463d0802502b6000c01887f1002100c63d18031002500de36b86e306ce2e441ed403182b6009401880ff0f3e1e941968327006e505a15bc1b5044900de19a82b71d4618bc74889f7131a1e644b58398804b1e84009803101fe000c01287a10f4a056c3cf80371a920d041a583251d790d2e5498a8d14f6297c53e895f15150d065368a9f16162ad4588895f1611009601880ff02b61e7c3d283410b6e42842dd802516364b0c55b40258f4a358c3d0879f016603fc1a58aab14f21e747318ac115ce06fc3418b91127a2c8c43c88a7127210045b283231f9e1cf41f8802486974b0c55d8a63236e1a0c3708b5c868300c43d287a10f3e03fc19aca6d153e2c445858ab512be10bc58443178ae206fc37086831a1d077e001835516760f1c3f880ff2242115416a865e80630c5c0018355065a0f1c3f8803103be1f02196c003078e1fc42974031862e0cb40188002865b000c3f8831701fe0d5464d83c70a1a2f2406e8bbf0f810c969619282862f0c5c18ec21102b50c5e3d2879f01fe42843cf8205282e081407f87a30f421e7c185926f01fe275400184270f6a4b0c3178ab7134e298c55d91b70dc20e646b9896912ce1d0c3a08715186223bc5de872717ca0ecc45f878702ae176217ecf03108d0ab600183c70a2903fe00182d70f3e0ab437f87a120ce03fc18e831705f90c7600187f11c5632d207fc0030fe21bfc3d08d7501fe0c720b3c00307222f3c178850f0372139a04bc72912e6059c04b42ad8f420ab418b879f04360bf600182d70e161fc46ee8bcf1be238d43e0948505724f32156c31700061fc473e82fd0c263f0c96b8595064a0ab425989a4864b4adca1243219b8e2a3218ec00305ae1fc471a9067057215ac5e7904517390c660c5840908b50c5e217800305fa184c88c856b17390bf600182e79cfa18a2170c24308b10b367d18b3c802b51b400a42c98ca61ffc40742c7949a0d1c54142bb837224f215bc5bb14890ace37c892a855b000c83794ae85573b7c3c942798d0639b43ee4259a8d6000a0d1c32d000500460088002831307cc12a8854827b3b3c5d188f48173277c47a409d8c5a0962001c79f000500ae473809c805300ac013802921062682001c0b90006056a05cc7a100261e8405c410985ba0e4c8028cc881e749ac55c8a8b101a1f1c14c92be8173068c001917f0fde03cc3d1810901721e9400182b3031215c42d885b5055609e43688a4707c635044c5899310320adc15d856d02021e04a4282ad003252bc09e42bb95021f7c3448e58856f2a2c56f92bf0ada4d1a13cc2c712de259c5b48bbd1a820c2c55d8ab914fa4b9c821816907ba001413c418981e61fbc00181890c510ace08480f301721e943f7800315622bbc92683e325b226344c9896b10320a4c5348533150605a495f878f057a) (ReplayFast.packedGroup 6 0xe4c76982ed1552081c3ea41098ea6511c03a8bdd1b664e42022c003001626b40248a772432011402e8c2301a30e6c44a405d8f56000c4e587a7164e4f0439387290942235c2c788410a86224c3d489ad243229dc1cc8969125e1a7c4b7881512ce0524024857d050a2afc7df82dd25b62454769916125c901160018a77073225bc40a896712d21e9c59387290e4e1ea44e587ab157e0ac444a839b008901660018ad3157e488c084400da95e1682005c00300162cbc00680dc8017003406e800a8053180c33b81390bbe1eb42a593b0801703440068029034a08643d8800315a6272c55f922305ba0e4c0a78d41105a304c08792bf08d610b414c8975111a0b0c02c805d20423e1c005420587d2103a0d2c00d005206920fdc0031d3d069606887b101ba000c1588ad2826b000c4784029800607ec0148b190de60b5c09a81a48053003406e81fb0152054c001909b00522aa20fdc1fb001a037405441fb8092003430187fb040a18f42d085a30cea19e4260856b031a127c7fa859c826b000c0a98b18801b04d40068b510435003609a800d00c6022637993990e963c2c3ae8d61226a52bc04441f99586272454c41a596a20686109806282a71bcc031874b217904d6001800d009220ac0018fa702631bcc2b694490fd209e40a940a9800620aa014c00305ae1bcc3fd8e7d217a1e04572873919fa1b7ca4b878f14022afa006c0d1001a000c58c80630052000c58c806314de12b407f400d81a200343ce80a881fb04bc56a40a980062cbc53c8725165212b403bc7af1581003606880490afa03f403b8063001a00a6788837c801b1cbc39886ad0f1e25a44b3896b125e2fcc61888ef00362ef4704802908621054425800d074e09ec66f89c907ba0fac345852d0c6e35cc29c80a9034a2982054c1bf1a020bc437a87870bb10036398872f0f1e25a45f98e090942235c2a1889310ea259c5a78bbd12de2054618892f14ca003419781fa80ef000c07e80d1009215f44e587a914ee4864569878f056225a44b3897106e624bc61888ef177a249466f80a9026204d40558181026618bc03b40a980b6146c28e85170d3e420c3c186870d0a22f42eb884f01521af2098c0030e521392055c0030f1e259c5de8cdf12e620644b488ef186224bc4e58131026a0e9482d8d0105e21a7c055812502561e1c16f82a7085a174c23183eb0c6e278209ac00319be272c4238415100e50a44ca41318006272c09981a081fb034435680490afa109c0fc878f026a25a44b78967125e30c440a8bbd169e00a40988063003603f40d981fb8e621e3c4b48bf31c121cbc2a18893058a128446b887508621c944b38b4f177a25bc40a8c31125e06fc0068225120a46ac0f487b70d161ffc31b88028263000c3c78969125e30c40148967169e2ef421386ad24322aa416d91ab0262001c58783b30c5e1c9c28d851d1db2200a098c00315521e3c4b48c3118c62414098828112ce2ef45a791ab065e29dc4b78815084e1ab40228727164e20343d7922c83f3000c3d48b5106f904d6185842701a21ab4024857d0f1e25a44b78967125e2fcc6188815177a00a409a8e0900c61cc4397801b0a86128443a889311ae06cc006c1bf052e0b1411281fb001a00043438d09185d06ce3d78a62826b000c41580031f4e02e63fd86f1040a15b45aa4045800630c4497857d108e150c250868311261a7c7df8479008a04d4572903f008e09cc1d980b9119d04d63788d84826704cc09a82f8834308dc30040d1849e034410c81b3151209840d0800315121b7c5408b5115210686001932b14fe29ec54989a115221ab43c7896912ce2fcc5de8b4f0e6231cc3e3804f0c5621d42d180e121460c3c15181a103f109e65d390b519f900460c6801084c3000c06882d7084e1bcc0d98a7b15262a244d08a9100c61cbc662874b0ab242f454383590c5e098436f82b3150109863c789e912ce25c45de892513ee198c09683b081a30344127c00301ba2a420cac3f307f60a0a068c1b3032a000c2138a8914be0e644b8892512ce2ef437081b314f62a4c4d08a910092018c398872f01a227a41278007150e0ec43178e05025a01de15285b700ed093e001874b084e268454887fb16ce2a0412783a104b31ebc53e424f876216f40db40d18006297c53d89a1152215f42f087b706b217cc10284a1150220fc2de80d1036e1ebc91f41b380062a2454881b30dc2093c52f41b380062a440d9824f9c52018a0d9c24f00062a4454481b30f1e259c03187250f5a2ef453f8a930d5a337c03a8c9500320a443d7880d07c629f20d9d09b0366093e85080031c8a2a42102c6f12472012c67e84bb1b7207de16780188367000c3fd8a9100c61d2c5b389b482df15c409e41638006296a024c04902b503763d68062809318a406e8049071205c406e8049071239f407684b681bb18a406e804906ca0d9c34083a302c605bc36b84b71cfa000c1c4841f08a616140d982f317f622642bf88ce8367162c2c18d1482df000c0b1856d009203741b283670d020e8c1c4841f036611e42c0858d0b1223d4467893912f2226465f82f508a606fc25b8ed102de01e20d9c00302c60374024836506ce1a041d18389083e06cc34081bf1f2e336c4968583119d06ce25b8e7d0b0a25943d681b282c701241c482dd035503361ff865a8197))) (q (q (ReplayFast.packedGroup 6 0x25a43988967177a25bc5b4829f003618d42438dd704f22b3a000c05b000203f40c180768347381c0fa870e80ef000c369878f00ee25a20c1c6d30f1e25a400d8681125e2fcc398800b18e2259c5de896f16d223bc6188045009215f43978c652122068c705829f0942150c02f84150c6a381441f888b11d61f246eb825507ba055c11781831c8a08e212cc5770bce13d42ea423995762a5411c8a6283071e1c48a818325c908e61ad896108be13d43d685e70ba908be02286d30f1e002c4b4892f18e22fcc398801b12ce2ef44b78b690346382c14f8e05084e08bc3d88e90845f179c48c41a38da61e3c4b4801b0e4a48ec55a4183837e20dc7cb8ce708ca1a9a015c5f90c5e15dc2ea866309ea16dc01540fd808a2a1c00086d300161e3c4b4892f18e22fcc02d80fd1f16391453e40fd950e2a4c369878f0e62259c5de896f16d20a7c31a8fc91ae629f43d793208003016c022800b1646060c024857d001601145458bf30e6226fc584872f1c1603f461884a10002006c3d88ab881fb002c0228a8b161203f40c1c9690ec903f607e90f3137e2fcc00d872f1c161cc455c84a103061a5c47a40fd937e1e3c4b4896717e6006c3978e0b0e622ae4218894f01fa1ec20c1c9bf05b609cc551845f06b60ffc4b040fd977a18bc39285e7068a200a02dc0a9008b01143d3806300b5025650285650f9d016e001805b008a1f8c024800b135a23cc56980fd0c8a2f743d585a101c22afc16e83930306229c04a8aa9192a06147d3418398620bcc06085970b324474308847105a630b424f40fd80062b4c3d38b2713961a0436989ad029229dc07e87870aee19143d585a1157e129c7718949072624e444c87270e52313c458903510161c5c1c540fd8d021b4c4d6810923d9016e02287a700c6000c02d8e7d1f4d016e0018045001626b490c805b12d24f2a02dc00314ee1e9c593842711e61a0461887290e4e4f2c0018b27139605244b381090f0e0bc41d9839b206a139a022c00300b6011400580fd03061b4c3c78969125e31c40d181b3952601de00d80772311068e369878f12d208640d1815114fe006c3d88aac82a31b4c3c78967177a25bc5b480850e5e1cc44b98819036605441f68791130e0b920d9c6d30d023194042829f01020eac449919b13d1068e369878f12ce2ef44b78b69010a1cbc3988159049e2ab439287af159d060e00580fd00b62c8c0c18acd118e2a2c1d3898b08d6018c38887af01e5060e0058a8b00361c944858ab881fb03f41388044827f15dc0c140fd81fa1b4c09f804500b6002c3c78969125e31c43d68e7d02b21ebc0b5ceed155d057673e89b482b31b4c3c78967177a25bc5b4812f074240ba097c7310da61a04632872f12a61e6c82640fd827e011409789690f5a016c0058a8b027e011402480fd14aa2fcc7048731186226fc73e8adf02b21cbc34d841519ce20220acc9bf0e5e128449789bf02b223d415d87fe82b326fc16d8273154640fc0d881a2801b41bc006413f80c6016a097c00b0f1e03f673e93d4812739f416b835b01a208a4636809281a31684a57866f0595016e001800b16421b4c5978a91008a019402d86d30f1e259c5de896f16d225a43d6800315a61c4434086d318ca02144598c311522337c040888b0f5e016202dc00316421b4c5978065000639f457287ad00061c4459086810da61e3c4b38bbd12de2da46328085169e25a4618892f00b61a7c81f851b01a205348d5863901fa098455487c9047208bc1fb908d157d034600189cb0bfe194c4a6827302d5016e001871111de2c8434089cb036206e407e85eb0ca6034442887ff00b6147447a8e590a2e056207ec0032356068c55440d1838204fa032c003165e1e3c4b78b6916664b4c266404580ca0574022800b21e601249e58969125e2fcc618812f14f206fc07e93cb12d224bc5918a79037e3e5c8798bf30e5e006c560873118e225bc5b48815084e1fec3d88e090862223c0688fbf06be2b9c13084cb192a2282097c04502ba019400593cb12d243cc00d804904b206cc5f9801b186224bc0df812f04f31ebc5564259a79625a4879892f18e2259c5de896f16d21fec12c868118ca09e4a2f81a506be098213ccbf30e6205340c5864712a619e4704860284c31feca2f87770ef215940fb4259a79625a400d900e80cb05740328258849f1e3c4b38bbd0652105411bc3ab205d0896280872280cb0114549800b262243cc545878f12de2da44b38bbd18ca424452f873112e620645a789a102ba0dcc19c8a7b044a29fc79c83e308d61e44032422580923254a2f89b5034b1fec055415d80c601120a7c7ff112103460ef90db0c220b5405583ad1cca517a055c56d188a077a022c0030016486453b8a9121e61964024857d279625a44b78967125e30c45b48bbd008a000c3888b2114ee48647cb851b1522308400189cb01a20bf2022c003164224bc7cb851b0d022cbc632808516662c9c6b987c71a2e1ca40ae8fb3117e02ac407400b80161e9c00180451181043e16e8bd68213000c0a74045808a1dcc00540458006002c4d687a72782011480e86f30212043a0a7c96725b6308a087c003161e1d4c08786df0caa2b92087c003021e308a000c7ff0b760002087c0030f1e25cc40c89691862259c6008ad30f4e2c9c394901d0432272c0a482dd25b6) (ReplayFast.packedGroup 6 0x1e0ad800100b606cc1c4861f090a03dc003865b02f216140d987b10f5e18bc2f3821e82f3016c000838901ee001c0d4865a81ef121430f817901ee114a0bcc61f02f206a63d7801c82f3121432d8173803a054e37f8c8500ba18bc3d6405b8236054c0b98b2302662c445498ad514f2478c1d386db00b627a20b9c11b000e054c0bc817316122a1c0a789b7159229b4149896712d62ef4a1887b10f7a48ea0b9c11b000e054c0bc800103521e3c0b986d1166906a63d78d490f62259c5de862f0a6e1f120bcc0971e722ab44d38ab9156a298c36d829313d225bc4b385f90bce2da45de9431138a4cf20a9c00102a62c446a48ebc82a7046c00384270002054c6a487af02f22c243fa8b0b14da1e3c4b7896716d22ef43254179800235240b98001084e054c6a487af12ce2ef44b78b691d5e16dc3cb864b15bd05ce3c785b70f2e1b6c56f41539a924a0a09fc1fb029d046e10d8b8b0001017e02f8a988017410c6eb822119c90006000800b0f4e046a007c7e30c8a1f3c2d0854522b5002e09f800f0002187c1c48365036611b400584530b0a05e2005c00b00020d940d9804902a612dc05c86e307b504fe0058001001e0d941b386d507b61b5c00983890c3e12dc0b981b308da0e7409f8e7d08a505e60d5813f85ba006c1f188c713161f2480987c7123a11ac4ba8299037e0704604400d801a0ffc0bc84bf24c5040e7dd838e8127079c049400f8002004c000861f001600041c48365036611b43d68103011212dc0b981bf00362d040078879131617cc3e487c71826011431c8f410d15040e00081b306ca1eb439787310e220e241b3868102061ebc1c481b308da196c29182dd168225fc4bc81b911a222c409f410386ca0d9c0d9872f0e6211b42f9804502e61a0400d893913163194042879b209a1a2a005c00103ca0004242800b08a6187c1c480f7835606cc00d83e3118e3c941b440918e621cbc7058430806f1c94220400b80020d94048800b06ce0d940d980131e2200dc0d484b68017187c242801306d2002c1c4407f82f2498c2b184ec80bf006c453820f0d66027a02ec1b30036262c3e4810307ba498c21d400b8e221b5c25b86d5084e06cc236869d00161eb402e897f12f222745de904900bd017631781b30bce11b4005865b0e5e1cc434084271c161ee4022839105da22a402f898b1322249407b852d00fe05e421d82db00ba23420bcd45920de352a07bc46d0366179c317807d08521a2c331817501ee1c041fa843a80fb01f40bc84290cc5017e022862f0bce1cbc3988a3b054a10a402f868b123e465a176c923131a28ec1528429232e1a2a005c72f0e62006c005898b008a28ec7e4879b212e1a2a048c00100261ebc000836501220d9c78880010366196c1b2809106ce001c0d4c2d70de60682001c0030351019e001806685cb000c3d942e18006170216fc0030c4d0b2e0018998848b000c12242c780063e9a162c00327f90aee0019334856b000c37742b380061ba2158c00322c90ab60018624854f000c83f429b80064f1214bc00327550a1600193b48507000c2ee428180062cca105c003041509e6001853a84e7000c91642718006488a12cc00307b1095600189ca8473000c593422f8006108a0fac003155106ce001841e8313000c569418380062a420c0c00315e9055e0018b20829f000c587413380062cba092c00315c9048600183d28213000c1eb40ff80062c62063c00314ed025e0018abe8123004c30f84850e221ebc048405f8c5e2ef43e488cd0e5e1cc42f3805f008a23ac3458e0502ae096448c409180061a041c4841f08da196c00d8939131631940428fc901021a2c445839d05ba1cc40228e0b0bf225e45fd8c59116204947e940458e62307a005c39d05ba17e40638bfa8003000c0008b190ee6000c0008b1900c6012400080911596011432c8b1b00162c4c544857d012e231c4b4898b0f1e50c43fb87ad0652240c2df87af00062b2c58c89bb156e489416e80fd834e03ec8a740978006000458c80971511024600180011632018c022800b00022c4c048800300022c64544878f12d2025e00d80fe812343cc73e93b2810f180c3fd823d0c7a19e433a9071031a159463384c511861672022c7990003002c000804511e5017616d86810942150c3ff888b03720622022c00300021e9c34086d3135a0524022800b0f1e25a44b78973125e30c45b4881918e2018c5878b2702121ca43c3805d15a6021c1d2818113660bc421981bf0372053c161408780060524369878f0d021e9c0848969164e1ca46188c23199206e4043405d800601240228001029226b436987a70f1e25a40318b0f186225ac3d58abf00ba04842f4839b0122041441880c10b32165c29485c080bb000c0228001029226b436987a70f1e25a4005892f18e2018c34081090f562afc3f285770af21e1c593896f16d2017404b8aa90816078c0e3921d13450006022800b0002402202dc5e70f6100060018001008a002c369878f12d224bc638805b03662cba02dc0030da61e3c4b38bbd12de2da402d8a91150e29fc398848708de0a7a02dc00300b63c6a03bc5bb02c5016600192232086016202dc05b0da61e3c4b48c3117e6382c1d78ac913d205440df813280b71b4c3c7873112ce2ef44b78b6912d60a7c02d8ac907da21fa02dc6d30f1e)) (q (ReplayFast.packedGroup 6 0x41042154027816e0164011814d003a001c0008695004e325400d88c71e92017c4df8acd154609ec44e820480bf006c4b4805f0f1d009e79c86590002131c6a480fd004e006c4c588c705ba3ce45778acd24d603cc2f689651a821c7c08c40278036262c16e944d1d3617ac48385bf0bda40945fd897f1306009c07340b780b2008c003809714fa269c556813d03de1e3c4b58c951e9209ea02cc023000e0164047807a80b3008c003805914fa02dc541808f054102de545818b0ff600046a48a810db21e3c4b38647192a2d3c20e867914f6185419c889714bd016601180070002016405b80bb8c52023e0c587fb011d02de6a482c7003625a43c786d1073a352416e818b0ff6191c33c85e117f603040dd405983161fec02c947f011f15b45cd4059812e062c3fd808f000235240f7878f0c8e25a433c8bf30bc2185486d87b905aa0e4464e809b0b4d008e00e80070cb2008c0d9846d0712187c1b3865b05ba006c1ce88c713160164090845301960f8c4168cdf1a820e8c0d3891d229e10ac13b80c1036204ac15e8975082a447414785f10492046202cc001000e0e2402c8629000e1fec000801d0712016405b801321b61feca2f8c6f0aca199400c825b03f502de2cb85951eda31ac24d84c50a0202dc009405986ce187c32c86fd1a920e8c06582610025008e00e80070002008c0b581ab026601640c1405ba1b60b5464287811c5619948da405982ae049436c80970f1e25a44b38c3111662ef4a268e9b00b6062402c8cdf1821016e0ab81250db21e3c4b480bb0b62016a05dc7fb02ae049436c878f12ce2ef44b78b69012e185486d820f072202ec37f80c71f661f1c3e487390c5631bc2d08565013502ee16a87fb04c202ec0eb820a841f055c09286d90f1e259c5de896911660b745b880c103761bfc0638fb30f8e1f241c28739050218ac12481fb86c616820d5c16b136a05ac01185e103562c8c5608ae7073a1b644f441ab82d6008c2f08007000206ac79c89e90da207bc74e8b4083df2ae436c8aae835717840d582dd073a2fec4f480c10da206ec314405f8db2017a0ddc7fb21b6166416a87811c5619948b341ab8ff6109c2f0800115722abca3f86d90c22185486d878f13d20b541c881ab28be0eb444b91c708ba11642b2946d06d906ae0eb81aa82d700046a4816b004906be6a4802482d700046a480230bc205ac01e417b8f1e27a44b7896707422da45de944d138905ae000813d1db62d02073c01b13165134073865281fb16d407e40e791f221141ce82dd01ce16fc41489650d1a06ea09ec0011a924712011c023003a000434a816b027a26845498183151629f45408a7f0db20f8c09cc78f1a4e259c4b987910be204e209ec023027a2c8c0998ac115ce006c36c8db0827b05ac011801d02f609540ab8189012e09c409282dd0db21e3c4b4896711662ef414281af1d36513441685cb021604f4329417b82d6008c3148f39003a001c00085970182000c6b18f4905e62fec44c8bd5177a22c44fd85c50b8631a43c48ab9134e2ab435a8a948007165424d8f6d0b2e041c321800318ce140405b416b8046007400380010ff605ac5498a8b14fa2a0436c878f12ce2ef490485970b2a3db46358c670936140405b91f9000616820b5c02300f6008c1638007004618a43fd85970b2a31ac0608c6700320b3c0b582dd00360e744c58b710da21de439c82b90f8a368c3158ff50b4d02dea2f872321fa48d2011c007000235242b6801d010e02dc549818314fa2a0c53f8f390bda0f8c71b8023194d02de0008007010e352400e84b1000235248e282dd016e3ce400d938312d21e3c07e85ed0b6a259452486af24d103f600d88c705ba2b144d78a4d07c603f205bc2dd1a921bf42b68157031209c40c083930ae202dc95f842d057a05d433b862b1d1a08e4a2f817a816f2324462896b11a22ef43c786af1a81021e2b687fb0cea52bc167824c804718ac9a6401d800e007400086e70c7a008c05b8629273207145fe8603187e177c3d6940c805f07bc041401d8f6200bc258802f000e1964043838906ce0e8c32d801d0195061e3fd86ff05ae0c6413040cb8366006c4c588c7073a0b7423684530196209c1f18d4108d610b46098747030d04e65de881904fa410c4e94087805e00940438628804b00940c04087800e15b4043863d1e7204e45458a7f14fa0f8c3d690c1151a49a40f7ccef037317849a64139810e3ce4003802f0cb21eb409c81fb0f1e06fc00d81ef118e262c58e8a71159a49ac15f81b883f725a44b7896703562fcc618805b00362da45de83fd175a2ae45318abb28621b6c4e241398f5a021c003856d0c7a000411e84b9096a36d444b85070c12177c09c867683df1b6c01841bf955a2ae41498a62837311ac4e040878002001c043802f0c5106ae4b4896f12ce006c5b48bbd1572298c3258aba810f1fec31e9071049a0b540a5402f800e021c017861f0f6206cc229838908da180c32d82dd07c630340d3402f8f6200ba0d4c6db0db2299a017c087000e180c0008d490b2e18f406081071ac63d240d4847b005e2a2c52f920314f500be13c8f391ac60bcc44c8c31169e25a40178ecd1fad06a63018f6d0c7a07bc2cb4087810e001a00ec7ad003905e643189291e3d001e0ad80010702001a07bc2bb0505016e0c0801b1561) (ReplayFast.packedGroup 6 0x18fc05987eb059625ec4c583dd1bb2498c10d8a57096a122c5ef85a50b4200460778656800b00146f5400f97e63e2c7e4829e800b0124000863f068e294c52e8a5114aa086c00082ab0afa02cc263870b000a0ffc03f40058da61a041a3899b02c63b7c059830b0fd60b2c16e89391316424451d8fc90ca61a2c2f588e1012225fc468857b08ce1292000c00500be000400787530dce1ff46459447143e05b45ee400f800a017c3f187ab0c8a0044007841b00f6050c314407b800a19140008d4922b61682007c0050fc61914007862900e732540c2400f800a00046a4800e80bf056c00281490002046c021c04b003f086c37e8f9b09323dec0a384e30ad20b82008c0050022008c00f403d829215b40438db5172a063416f40238c8a41ec31485a1011e01ca010c1810b5a053a00fc15b002300143d38013002200046a4801f027d004600080051a921f9432280110b42456c41e81c6803f000400287e5003e1b9c6458043243a44e400c401f800200144d687e50f563524941801b12d2133c95a81a90f1d007625a8e0e800f1c444e940058002001400e8007003e00840118647169218a2011c0010dce322c67e80190a9e4e5400086e7017a1dea010c6e717fa350c9cc8021011a191c64a85a3009a0dac0b690b5039a05e478f80cf03a2436c88e806d05ca051408140218dce322c67e801927224e74640817905ca1b9c9c9939519021b249c28f1f0ef6077414686710205007e0008005000e004405d801e80231fec3738c8b09e61fec373818b0c8e19e42d190db0d4a05b498c400580460664008801d000e00040028647007a2c8c0998a9315aa0e9c0108ae70db21e3c4f489690bc217b46188af7020e030201ec05f007a18a202fc03d000a00440118007192a017c5458a8126561b643c78967177a410c3d78a8c80bf001c0028c950002004402f89bf02ae2b3494c8aa304f60b6c4b58ded1239017e0038005192a00f400882c71f2a02942de80e6807b00046a493830002352401280011a9200f400380011a9200140088023003a45fc1d3805f06e201ec05b85ed13d2032e2da80ca80f703bc209831e80bf352437e856d192a017c03d85710b6a266c1f28a4480f70e9c52689af15360cf41f486b321fd017e1d3878f13d217b403d4005802200740038001000a2c8c0998a9315aa0e9c02f8ae70db21e3c4f489690bc217b46188af7000603062cb80c10559017e00080219a924a8a002c023004200145458a810db21e3c4b78b6915161ebc99092d5151900160108011003a001c000805f000a26fc0ab8acd15be29c41d38ecd0dca27a44b585e10bda09ec57780032531001602f80210022008c00e8007000206a407991ed018e03dc4b7896716d22ef43d7828104721f1c1ee800481e718a40d4878f12ce2ef44b48c3117e625ac3d78f95074e32fca18865d0bc21ef413d8003253d017e010805f01ab489c56f405f8042004400e8007058e18a4000805f1f2a0e9c06a80e793562a641f483a703f225ac3ca833d0f1e1784359808281ab1bfc36c89e90bc23db42cb85951926035424d8896814b0e9c525899b148a1b64965879480bf000c3088615112d00860008d49007a001c0008d490dfa15b40088023003a4e0c01083710096138425c84b50032029407b80011a9202dc02f85b50f1e032e36d8a40816f2b144d78460814b28f459e40219a9200943d78219004217b42b885b51492295c4cd83a716c21cec1f2897f12f2020c44e8d13177a0fac1f680a480431ebc6a48ac5149a2bc41d3802115360fa45be8cce8043352456283a7149a1ebc5788817135e08641b9830b00420a443de889d1a2643ac052898b13262fcc47788191c1232fc39685f113ce0bec2a1884b0c9e224c0868637141e176407d8e16814b3a6c6eb86530c5621cc2d084a7250a1572010c0190972008203dc9af12d2259c4b98bf3177a20647048cbf28620ca42f085f113ce105457880a510de05d4a57867680bf17b41b9896912de259c5f98b69177a32fc532864b168d00460088001000e0074011802700f5004602f8023000e004402d8628814f16f4092405b8c8e062c3fd841d0cf24d9c732401180be008c31480070ff6000405380b70022436c02d82d50da21e3c4b38bbd019619a433991c70e721f1c1ee845506da2dd40b240cb88ba11641ff836c80231fec6358f6d0b2e006426282cf0022312a05bc7fb0dfe0b5c02d8c6b1eda165c00884c51895017e003800100460074013c08f004e012c0438d490dfa15b43fd84e119b212e416f8019059e0042013c0871a921fec08982d71da20b7c0c694010021008e00e80070046009c0d9846d0712187c1b3865b05ba006c1ce88a7118e262c02f84531a820f8c48e8747085609dc194888d058632542f2405f804e196c1c48023000e000404781b30036229c16e86290c8e062c3fd83670c3e325420e86790876185474b8897096d009e0008027164604cc5498ac1003625a43c780598db22b9c6a484b0804f0164011814d003a02dc01382550306055c0c4827105ba017c09286d90f1e25a44b38c3111663b3c5de8cc9021e0a5ca268e9b0336042c4f0405f804e06bc0004027816e016400e800700021a5479c802713422a2c53f83e300be2a0436c813880bf0f8c000856d0dfa352454185ed204a49a44c287391032)))) (q (q (ReplayFast.packedGroup 6 0x10e40004069800207540e590db04cd00ce00082d706c2379c63a8c0b0ad6184460d818b18d6471c50d8228800f0004034802b00e2037496f803327aa04a4136806b1f963d2400380d91645001e02f807916262a84003897f12f222a45de809f0d6636aa003c9bb10fa17cc2f8800700c501e61cb86d3154629541718079114e231c84a8e8e80f30e5c5f988b310fa0e1c34b8ebe80bf26a45668159159500ce034802b00e203743c7896912ce24bc5f988b3169e31c40198b2315562c6c1718ecf0e62017c6cd8ad503e60e5c43e87250039017e00082d700bd00ce3c78969125e31c44b38b4f177a01a4015807101ba01e4004c01702b23a6c550921505c60fcc04f80091d9e00ca03cce41154501a6000802b00e2037496f8c9506ae01a403c86d127aa04a42b690c503aa13b400c808b03fa035a03cc04904321e3c4b48967125e2fcc4598c7100f22c8c58d86810e622b541cb887d0bc217cc2f8859508f21a7c0e182e91e52066c6c9406980020d5c64a906f1f9652bc00c861100d216842af84bf089e088a03cc9731032259c5de896917e601e41cb887d00ff0f8c215842d0be617c413e84310fb501e6000807902b210e45654079800210e456640718002086455c89a715822adc0a88aad05ae10e402fc05f0b2a436c03183c3075a4a3202fc0010da61e3c4b4892f05ae0d8434084790d3e018c0d88e7d04523adc0f392f31e7e2eea029c63d192a08f48ba85df0f5a35ec27c813a80570124029807100be4f2c879896912de259c4b8896b125e2fcc4778b69177a2494638807f00f22ae454a8ac114c62ad455b8e9b0e5e35dc3988e05177232242f3862f12a604b4093802a80ff43cc9e58969125e31c44b38b4f12de2da45f98ef900fe2c8c5558b11146e29e4450868105c61cbc7c587311a2e2d94218853d07dd01fe87993cb12d224bc6388967169e2ef44b78b6900fe2c4c5378339154101fe5f9873100fe2c2455180a30e5e3e2c7e482e31f8218cc04c407f8e62003c5368339153d01c60ab8097026603fc0a781f504e61b4c3c7896912ce2ef45a787c71f9216ec004405f8432017c02e807112ee1b4c591839716122954222903080e30e5c02984271e921e3c693896912ce25cc3c8892f177a2064638842b085a09f428e84310fb601c202fc05300be037413580798f1e259c5de807916362c1c55083f317c901e63c78969125e31c44b38bbd00e20564584862f014501de3058c1c80bf012455c89a7152a2b0455a8ab70d021b4c3c7872f12d225bc4b3897112d623bc5b48bbd124a1cc46328e0512a617e44f480630e4a04b409387ad0c5e00ae015886880a7014c03b814e80a7014c879805f00fe3be202fc00100a643cc9e58969125e31c4726835501ba3be402f839107420e7c18081b10f3201e452e94670afa131c4b78b69102a25a4477892f00f22c8c5888a790d020c8c2f3872f1f2e011425088df013a235c01685130ffe174203cc1592011014e10c805327aa01e402e807f872e018c02f87ac80f3000402993d506ae0374941805f07220c0c726822300c600047e5848f17be51b460740538432014c726805d072e037402f80790da62c8c5848a5524d6441a03ccb1b12762c1a02fc78f13d225bc4b385e70be62da45de8b09136e2c440978b0680bb2ae44d38ac102a22ada029c0011f9601ec03f84950b4a168407786570a8e01e2024c2ef000100762f885f3082a202c4419258803709741c7401787ee4132008c075002900362da8180800b19346df4001800a0004006863f06f61d2c009400d801a000400280b321361e4c0768388801b000400280b321360aaa002c001000a1e9c4d6800d02d2004a006c00d000200143d389ad002227540094011800202cc19387e508161eac16b944308b609640a08896801b00143d38013000a00043d389ad068e4de40b140058002001400b838902e20e2400080b3064e0da41a184b7001a061c009400d86ce0d94000838906d20d0c25b8e7d07b61b540d9801300020c9c059800d0fd6006c49c8010802f0014000863f002e00040ae82aa802f000419380050c7e1fec05982ab05ae0c6400b805f05ce1bfc6a480ad10b1005e0008005068e058c52980170e4a0c8200bc001064e02cc31f82ab001a0b2c49c834714aa294c36980118ff60b5c18c945f01a2129c0498c4c800b00140cc80050c3e121400880170c5e06cc2f3838900020da419f8453068612dc3f5839d05661d442d781530745005e000832701660e241b48343096e0cfc22982d700be1bfc24281b30f621fac0b983a30bea014c0d88229048e080c026817700f616a407780df0032005c00e4011800a12141b3861f07120004059804906ca0da41a1833f096e114c043862f00ba086c385807b09da16942d0856300210176931805d0199021e1c4800106d20cfc2298343096e15f4242846d036602cc185807f07b6032434086d504a20b7400d839d1272262c0428fc90d1617ac442809112fe25e444e88d1116215ec2528bb5121a339406180b505ee070492c407f80f616848378176800b00143f0405f83fe4d6a002c00500be056a03dc4b5097251b4931405f80020d1c52882ab171616dc52540058fc2001400080490c7e02cc193834714a629745288a550c5e1b4c02f908d03ce359c6a9405f868e058c5288a5d0556) (q (ReplayFast.packedGroup 6 0x25ac4e98bbd0bee3a6c00b944d02160de40b7865280ab00040038711004a1a546a488490f1e259c5de8e9b00a6337ca1885ff129a0174055805500ae1cca029c0431f2900960298025254500be1f0908a804b014c9c180ad0cb2014c02180070f5a009436d862900021eb431e856d180e29945318a73254a0e5c1f1802e804b010c00386950f1e25bc4b38b69177a49e4012868919ca410c632819c804b487c55d8acf13860092056c05302b502ae1f18024814b2ae4566926b087a2c22051c4971b75027e00087fb06aa1afc71f8a0909361844880859b0a56035c27b86a928da0bfc22b8455031607da04ecb3502b5024e0d48adf0dca29c2048c62f153d010e0008043000e14cc0ad804b012218a43fd86fd0ada093408084e1059e232a048c629011b1bf404782608117000429983550d7e34142868ba1167a03bc172826128be1a848e38bdf03ed021e00085330c7a0d5435f850d1742341459e81db02964bec5048d5b09fa177a021c00700a6010c01fc00125be44a40358a090786076c3fd82d516720a3c97991ef007e27fca5786a50b2631ac474877080ff0dd400040438002001c299804280bf000429983551c7e2824035849b22022cf464282e509fe2f7c5d7946d2241014e003805f043618f402986031eda165c2d0823f098901e65d9800080bf000424c8f9b00ee27fa02ec0011df24b7c8948a470b7a2abc24c911a80570bac35340258f1e349c4b3897300162ef440c9043001f09f428e89d280170f8c3c8400982460002003c00725de002c012802b1e92001c0048b2315ee2b0456a8aab0d021b4c1cb82e312ca1e3c4b4896712e61e444599029169e20643988725070a0e1c0cf8e4a8013002c012802b1e92001c02e8009137e2a8c5668aef01164f5493d856d00f2196456683970c7a017c4bc88c523e206e4216400980160094015805d1e92001c369878f12d225bc4b3892f16d22ef45a78c710e624244004800f011a017c0458a9680bb3d2455c89a7155a2a54369805d0f1e1cc4490896f12ce1e445b48bbd1fe60a7a015c00700564bba02fc3f305c62ef45a7807f13ed00ae015800b000e021c5918af715822aac34086d305c61e3c4b488f50ae2017a043c007010e4e0a03fcfc1182601fa043c02b000e021c369878f12d224bc638815900bf017c314408d953648bc171840480bf000431e80630ff615b404781df0cfa017c228823280ff0fec407400b8016009600380248017001c977800b000e01fc5918af715822b543698d270412018a03fc00700fe4e0a045c3970f1e349c4b389730f2217ec5de88190e6220b46a0846b174a10aa03fc6d30f1e25a44978c7100fe021e00391c48017001c97780072706001c00592a2810b000435f87fb06aa0c6402fc05f00c5002e369878f12d224bc638802b000e002c03f80010d020d545588a630a1a2e8402580ef03622e0c7cb8aaf08f22444620400b8da61e3c4b4892f18e200ac005807f82b20372005c00112ce2ef4340896f16d21b4c6328355084e0c2c00587fb0d7e0b5c55d831900bf517c3be402b82b6001e015800721e6017c0ab8097026603fc063807f03ea09cc93f407f818e025c029800102c632540ab86810266095496f878f12d225bc4b38b69177a021463280170ca601c40c4818f105a35043158739050216842d184a70d7607ac3ff88f505d60f2422f80df014e04a46f0811c80e31fec00092df192a01c4a3684070c8631ac8ef89a50c22073c8d0407180021afc1aa92df22424c5403589a5018a52ba02fc00721e61e3c4b4896f12ce24bc40a8b69169e31c4038805f16464bb45558ac1163629e4450842705c61a040f8873116ca068c1888d1711ea0fc429e84690162208c32982b70d79017e038800721e61e3c4b4892f18e2259c5a78bbd11662fcc03f89fb01ba0234004805f154647c41cb85c51b5901fe038800721e61e3c4b4892f18e2259c5a78bbd0056037403f8017001229c455180a3036e0b8c5a5809f1d1e18dc7e080bf03d2038c3458ed30d9501fe06e842712ce2ef44b78b69102a43cc55c8a63156e021c54a90911d3607c4398814d011e291c41180f5155d01c6000800721e61e3c4b4892f18e200ac96f8c9500a601fc5918ac1163629e452e86810e6201c456a8d2700c617842f985f128be165c2ca84a108f23e5c0da87ff11ea0bac0de845f01ae16f45738129092a431412f822480e32c6c64a87fb0e4a01c4594407f8056014c00390f30f1e25a44978c7112e620644b38bbd0116023402f839700fe349a046d0f312d224bc6388967177a25bc5b48ab9156e2ab439790910e62093a045c02b00a6325400390f30f1e021c0458b130e4a1fec0388b1c81170004879878f12ce2ef400b8969125e31c44b7881525be0564a268e9b14de294c32787fb0d7e223404583dd28da1f1c3218739264619f2045c00106aa109c890931503ce01ac7b78129008e2b72043c42712ce2ef44b78b691572298c3fd864b157601c6a2f826101560d7a029c6030b2e014c2ca40078056001c0ab813301fe1a04369809704aa19643c7896912de259c5b48bbd169e5134632807103ea0b8c4fb809f07f623d40f982c880e3000407f86d30f1e25bc5b4868112ce2ef46328097289a25cc40c92df00d2086492f839100e20624138810908d610ac1368a1c80e3) (ReplayFast.packedGroup 6 0x5c01e895d000d00f600b8007007a013e0c4834d02c500f601e8017000e39341a68a5d148e24ec528403d800214cc06e4017802e058c0538017000e058c1a780c71cfa02a400bc007007a38f4000803d002e1fec00383270d7e01c4027808b006a0d7c16280850eee0b3c3a7802a806b00040258071011e2444620805500ce14a481382df006a0c2202ac001011e24440258c410ff641c463594af28da3eb498a84891679013e038808701b900f600b8007064e00f40198e251cfa3c62019c00105ae1fec96f8069006608a42128a1f031610747e5403d800214cc16b8085002d00b663b8228805700046a5884c802f3be400380171c7a056c003821b00020b5c193870b227e3f2c03b8569092a13b43bd85950b321ce42f08223072232ec0488d46802f3be410d802b007a00040038055064e086c02784c70f1a1e640ad8e3f14aa29744cd8a5114821a042f3862f002e24b44bc873100c63e2c5dc872f082a10c4250839111ba0bb48cf8d130362057c016869f0ffe11e4468859506f2065c170873906b9005e31785e70d022ef449b88cd21223a6c00b8be50bfe194c11d88e3119e00b43ff4055869e16ec536404f8002056c03b8e3f204e4684036828902c21934861402b80021c2c03d815b1f9615a424a84d8801f00041ab820719224534026811f01bd001e00781351722001a007c007001e00a63118000801f003c031401d8be617c420a802b0039003e01487a70f5a003c027805506fa51fc02c8ad5082e2bda02cc7ad0052003c02a837d0f1e25a45f9804f28fe25cc40c8967177a1c4400386ad00b221f49744059802e17b415887b725b20f8c416842b0a7e0a6405f4055809e001c0448054809f001c01487a70f5a1c4400786ad00b23d2402e837d0f1e25a44b3897317e622cc5de8b4f103203ac03789cd15822c6c53c8aab072e1cc402782e31c96222c1c2829503d2094a037cdab13f6304c66f862b017e168c151829901c20c4c153842a80bb00043d3874b0de602243498d6121ee08bc3bc80d7046208b41824059801e001c02c804180021d2c03a8c950082130419590fd06c6018202cc00f043500a600380290cd501560078b768053001c007804306fa2fd401440478002015402c8611204d00a6003800f008e00a43dc839104360166000874b0ff6015486d82d518de40ec3328d4f065500a6007800700860df43d387ad0e2217842f3805516221e3c4b38bbd169e00a202ac00100861d2c03a85970b2a3adc39182af0d261b3c8a68fdf01ae149481690fc8053001c3568a9f00522ad2023c00f00e2086a021c6f305ae0224109402985c60652011d1630001003e003800f0322001c3358007001e008c0148043049600042b686f1198a07b414582890a41010e003800f1a86018c000856d0de251243a58d61008500a6011800f000e19ac004d41b008e012c25d82e50ada1bc43018029001219049ce4047800215b437894490d260834021c00901ae436c80a8cc48047001c007866b003339f405c400f82b6001c6a18b50801704142f78395026d001e00581630086003c0038047014d003e00580070086058c02a800f0032029a007c00f004501560b18e7d014d010e00580a880430b8c725830f01ca0f12005c0010016008400380430fc6191402380590b42015496f841b013644a202cc0070016010c023862880ab1f8c04a81e0808f19143f180730285010e18e8020807b1bf404e400b800e002c010803f004500666a4803c8017001c005821b0042001c00086fd26c236d403685330f4e052435186a5091a074c10a850901a609a408892cf003248743ac84b90ac6155a010c773000d003e00092df0fce1f943228bdd134a0f0c16a80e904c6045487080f1087e255a005c0010fca102c0508c5100de03bc0e38a1a800f00040058043012e001c023800f026606040c48157004a031c149802112ce2ef46a0873902ce014e00086fd0ada1a8c9b086a50ef612340e982d90552037c13740478016001c0b180319a92029a012c6ff00ad003e299827880170094021800700162c8c5608ad5001e2bdc2f680591a4d003e0008397139a1a542998a790db60a4c693896f12e617c42f9881516d220646a48a5d15ce011c017800f13a610c44d989b10d15003e160827f0455002e0128043000e003c7a4800b15722b34551839705c600c457785ed204a2594934897911620a7438f89e48063352406a400f804a010c003800b157202949c18001159a14cc6a480931a4e178464a8002801700940218007001e00c4029805500161e3c14986d100ae4a9453485ed24d1015e5ed800080ab00040038043004a003c01880530a660172029c001155a26a456782b102f61b6436d8ac3180e2992018c001001e009400385330062014c005878f1a9206a2005c3e312d2259c4b9800b17e62ef440c887d1d36410c00b944d04fa14747974053804a010c4d38abb037e298c4b786db16d21cb43959171049d00c60038d4900a5003e00080250086001c34a87110a66015402b805d001e0a4c018400f87c60e5c4b4897300162fcc40c902510fa26bc007405d804a010c4d38ab1037e298c2f6857112d2259c4b586db13d223f45de83a907563a6c66f9431049e17ac2fb851b10a208d40864057955a26a45628a65056215c436d89e90f1e0e7c1d0896912ce))) (q (q (ReplayFast.packedGroup 6 0x6d443b87ff035a0072005c00106ce0d94011802106d2007c003800d00020e8c30f84530cb60e5c2f69025056a38dc4c287450e8e18e400580b4804300040068007003e008c229865b004e00ac1b487110c3e0f8c1cb836706ca026c016843b044e00c41ed86d5043a008431c86370d1601142f9817d194d0086000800d06ce0d9436a843b0c3e114c32d83e30d0227ec01d8811131a15e42bb88a9004100c6000800d000e02bc21d861f08a6196c1f183970ada1c2c094826d05a61dec39c82b51b56389c4c581f311663b3c00e402d80ba0152015c023004e0004003865b08a6187c242893b0f59008e01180010331008e000802d096e007c01583a30ae2196c011836706ca1a0430f803108760fcc0f882751eb100c603f80350c5100b601582e7004500ae000802306d2196c3fd836706ca1a0430f8071087602bc1f9802b096e1b5c0f88bb1115620545b48d771a2e110439c81a507b60d7c60280f4805701c40338032804700041b2802d0f5e056c000865b0c3e007c2428367005612dc018843b015e008c1b44031800212dc30f848506ce0da40008007001a0d9436b865b0c5e179c34080370f8a351c398872f131a262c1c883a11262344c47780a30942215c79b86b703621ffc12b8f97099200c201bc001000e196c31785e70e8a1d1c2dc80318002001c00683650e621cbc018898b13222fcc4928f8b00fa02d2018c007001a1cbc3988fc90f9214c4412879b130605fc77a402b800e0034000865b06ca007c242861f0c5e00b42138367043200ac21d80af00760fcc4fb85790aee26344c588a917e61cbc7c58731008a105445786a703e6392c18a80f9009100b60008037000d00ae04b806b00ce0b5c837802b0e9e13ec39182650059009e000801280470004003800d06ca1b5c10e81f107e60cdc5d88e27114e22a43a28bf3131a1cc43978f8b1f92026200fc00102a9006e0008017800e0d943d68036801b00042364007836600060038029001a001c00080ff0dbe049410b80a9001b001c014804e800f005c003800100a2032c9c14007802e18a400680010da2324c006806d00021b4400386ab091a125c03d80a1112d001e00086d1000e01dc03a940a802f003400086d100ae3524049400d809e000407f86d302ad000600387ab0002058c006800102c600c400d40018036000400f8027004638f400b895c804f007c000801b004e006c012895c804f0c9c044800700e6020c03c8e3d010e0b3200fc0010036009471e895d013e0842000c01b0052000200bc00700e601fc04380a5011200e46244001800215f401380172546001c3d8878f12d22fcc47e85ed0ae220748be90a70b6a29540328a568003005c013878f12ce2ef400d800700020164012803d00960dbc034801f010b026c894406980d601bc042405995ee01648ee4001802e009c3c7800700022bbc57b89af158a2bc43d8823700c900060138001003501964b38bbd12de2da4a1889c48003009402580070f62007c6a48c950136000c894861100de02446e48000804f006c003806502b618a401387b080cb352401f821a8037013c0b1800d009e058c00d8b91014d006e00b800700361eac027816303120d34032401b800e1eac0038073007a013c0ab801702c604cc0558069009601c41058939125e16f4092809b0252006c16a847909160a6c0d8807b051e097404e406980d2001a055c04f015101a605580970c2202c202dc6f32732026c05980690402358465981c9048252bc86d876d0ede19d2008c07f0021010e05680428037026c094805b00e631042cc84b509720274121850b003502d6022868a800327fc00040b386560002058cbff000102b644d800081570cc400040a5a1020002051d19f000102860698000813b035c000409ba5be000204bcfcb000102568f0800081234644000408f8a420002045d1a1000102266828000810f2fe40004085a0f20002041cd95000101fe1aa8000809301241a9407b860e000203cc303000101de1dd800080eb0ef40004073876a0002037c1db000101b60ec800080cf0d84000405d86ae000202cc1931589014653486db15dd013e7228006807b1ec400340178f5e001e003801712ba00940248007002e017411340178002005c003803d1c7a1f9c0ad821b0002001c01e83271c7a014471f804f1411014600b803d000e1e9c162403d80b200f4028405980f201460288017000e1e9c02c405d8636005a028c001002e001c193840b1036078c0288c50809f01fc03b403d8c52000451980a3204d005e01e8017009d01660318058802f00f40038e3d0002005c37982d700ba1fec10b804d05a21e0202ec007007a016400b802305ae1bcc0d08007007a016400b802316a101660fa833b02c500f601e8017000e2574007c001283644dc648800f28ae236a01ec017000e0c9c008842f002f005c01e804f844e001a01ec017000e257400b8007009e0094003801700b201b40038017007a017402c806700de001c02e8219061645fc1a68a4714a629341f183970d0217b404187b912ca38dc3a2897f05d218ac31c8d1316c61292037c00700b200043148c95047a1eb41f384a70fa228bc895406d8da6294c1a68aca80cf005c01e8007064e015202ec11715a9016652a834d159901560008c9525be01a4180810905a608a40ff8434807b) (ReplayFast.packedGroup 4 0x141728bdf0a06123c391815f0115002e0038001090a196c1b4800b08a6003c21d8333002d003e00780028017000400180430025000e00081e50002004c3d78001000e007c005865b00060e8c2f6801d08a60ad443e8739004a056c4bf84b7115217940298628803b000400980010016000c1d1801d011a0f4200ec15b0007000432d861f004600742298d41131a22a4013800108a6007c005861f004a12dc2f2802100063254a2f40238002187c3a8801d08a6002c01284b70e72196c00f8021010a01ac0378b390006023c14387232896008a001c00b010a01bc59c86a900d6352400f8c950006164c03d828706c61c8c011c54d0b4100860038001090a18bc8e48368803b000432d801f0016017c01f843b015e12141b480010016009425b833706ce07c4213861f07e6392c71388ab11521d143a38815131a3f246a4808107b6224c36e80da801700040cc8001000e00341b483650c3e0d9c0118453001612dc398865b004e0f8c1cb801d07461cbc00f85ed204a0ad471b89850e8a18e440c8876803b0004003800d08a60da41a483650c3e3694388865b07c60e5c3d6801d056a38dc65387450c7205f405a401d801a001c1a48da50e620f8c1cb86810bc217cc2f88595082a128423c8329131a262c4c88993126222cc40c8f97005e)) (q (ReplayFast.packedGroup 3 0x600180290002079400081990002187c1b4865b001612dc0068453069200140578001000e10ec22983e3072e000c5c88f4d17e622cc031887d070a1d2c2f0824900c100160008003000a003400480410025003600680050ff6003c17280030032011a007c63d0c06071477b8596801b00140088002801700140018131009a016a002c001000e196c30f8369001612dc002845307c60d2412280dc800b000400584b7090a196c30f836906ca001421d80af0036001c006833707e618bc4fb898d131622a45f9830d19d61cbc3988f8b03d2038c20a84a10ffe202472a40058016000c03f80150eaa130c67b8095013a) (ReplayFast.packedGroup 0 0x866b0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456250 : (runProg 6 (evenMask 217) (s2456250,get4 s2456250 0) p2456250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h76 h107 h120 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456250 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,(R Z3979 u76 76),Z928,Z928⟩,Z1562,Z2355⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3515,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4051,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1707,(R u57 Z2490 57)⟩,⟨⟨Z548,Z3713,Z548,Z548⟩,⟨(R (R Z1317 u89 89) u122 122),Z4137,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1889,Z2687⟩,⟨⟨Z755,Z3877,Z755,Z755⟩,Z1442,(R u44 Z2119 44),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3373,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,Z3997,Z964,Z964⟩,Z1584,Z2377⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3569,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1127 7),Z4070,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1743,Z2583⟩,⟨⟨Z633,Z3759,Z633,Z633⟩,⟨(R (R Z1372 u89 89) u123 123),Z4156,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1938 70),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3907,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3417,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,(R Z4015 u76 76),Z1000,Z1000⟩,Z1620,Z2412⟩,⟨⟨Z421,Z3611,Z421,Z421⟩,⟨Z1174,Z4089,Z1174,Z1174⟩,(R u107 Z1786 107),Z2626⟩,⟨⟨(R u70 Z673 70),Z3803,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1388,Z1979,Z2820⟩,⟨⟨Z863,Z3928,Z863,Z863⟩,Z1517,Z2276,(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3479,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z4033,Z1041,Z1041⟩,(R u1 Z1644 1),(R u44 Z2448 44)⟩,⟨⟨Z474,Z3645,Z474,Z474⟩,⟨(R u57 Z1226 57),Z4108,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1850 u108 108),Z2662⟩,⟨⟨(R u71 Z717 71),Z3840,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1412,(R u120 Z2040 120),Z2850⟩,⟨⟨Z895,Z3953,Z895,Z895⟩,Z1537,Z2329,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z3983,Z935,Z935⟩,Z1566,Z2359⟩,⟨⟨(R u71 Z308 71),Z3522,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4056,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1720,(R u57 Z2499 57)⟩,⟨⟨Z596,Z3732,Z596,Z596⟩,⟨(R Z1321 u122 122),Z4141,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1902 u69 69),(R u120 Z2691 120)⟩,⟨⟨Z769,Z3881,Z769,Z769⟩,(R Z1452 u61 61),(R u44 Z2128 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3380,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z976,Z4001,Z976,Z976⟩,Z1601,Z2381⟩,⟨⟨(R u1 Z373 1),Z3575,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4075,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1747,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3771,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1376,Z4161,Z1376,Z1376⟩,(R u70 Z1949 70),(R u54 Z2760 54)⟩,⟨⟨(R u65 Z821 65),Z3913,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨Z163,Z3437,Z163,Z163⟩,⟨Z1004,(R Z4019 u76 76),Z1004,Z1004⟩,Z1625,Z2416⟩,⟨⟨Z434,Z3616,Z434,Z434⟩,⟨(R u120 Z1193 120),Z4094,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u44 Z1801 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3811,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1392,(R u71 Z1994 71),(R Z2829 u56 56)⟩,⟨⟨Z872,Z3934,Z872,Z872⟩,Z1522,Z2285,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1055 u69 69),Z4037,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1655 1),Z2465⟩,⟨⟨Z512,Z3663,Z512,Z512⟩,⟨(R u57 Z1234 57),Z4114,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1860,Z2675⟩,⟨⟨(R u71 Z726 71),Z3859,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1422 u76 76),(R u120 Z2049 120),(R u120 Z2892 120)⟩,⟨⟨Z900,Z3958,Z900,Z900⟩,Z1541,Z2333,(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z945,Z3987,Z945,Z945⟩,Z1571,Z2366⟩,⟨⟨(R u71 Z313 71),Z3547,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,Z4061,Z1110,Z1110⟩,Z1725,(R u57 Z2506 57)⟩,⟨⟨Z607,Z3739,Z607,Z607⟩,⟨(R Z1346 u59 59),Z4146,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1909 6),Z2700⟩,⟨⟨(R Z787 u76 76),Z3885,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1481,(R Z2142 u58 58),Z3096⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3386,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z982,Z4005,Z982,Z982⟩,(R Z1612 u64 64),Z2386⟩,⟨⟨(R u1 Z383 1),Z3589,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1150 71),Z4079,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1768 u43 43),Z2598⟩,⟨⟨(R u6 Z650 6),Z3778,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1380,(R u7 Z1967 7),(R u54 Z2771 54)⟩,⟨⟨Z845,Z3918,Z845,Z845⟩,Z1502,(R u44 Z2237 44),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1025 u5 5),(R Z4024 u76 76),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1630,(R u107 Z2421 107)⟩,⟨⟨Z447,Z3629,Z447,Z447⟩,⟨Z1200,Z4099,Z1200,Z1200⟩,Z1828,Z2647⟩,⟨⟨(R u7 Z694 7),Z3823,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1400,(R u71 Z2002 71),(R u120 Z2836 120)⟩,⟨⟨Z878,Z3942,Z878,Z878⟩,Z1528,(R Z2297 u61 61),Z3245⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3500,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),Z4042,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2475⟩,⟨⟨(R Z521 u76 76),Z3689,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R Z1291 u58 58),Z4118,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1869,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z732 71),Z3863,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1427 u76 76),(R u57 Z2070 57),(R u120 Z2902 120)⟩,⟨⟨Z907,Z3965,Z907,Z907⟩,Z1546,Z2337,(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z951,Z3991,Z951,Z951⟩,Z1579,Z2371⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3563,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1120 7),Z4065,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1733,(R u54 Z2547 54)⟩,⟨⟨Z619,Z3749,Z619,Z619⟩,⟨Z1356,Z4151,Z1356,Z1356⟩,(R u54 (R u6 Z1921 6) 54),(R u54 Z2706 54)⟩,⟨⟨(R u1 Z795 1),Z3902,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3410,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z992,Z4011,Z992,Z992⟩,Z1616,Z2398⟩,⟨⟨(R u65 Z396 65),Z3595,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1156 71),Z4084,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u107 Z1777 107),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3786,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1384,(R u7 Z1974 7),Z2806⟩,⟨⟨Z854,Z3924,Z854,Z854⟩,Z1510,(R u44 Z2241 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3470,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1032,(R Z4029 u76 76),Z1032,Z1032⟩,Z1637,Z2435⟩,⟨⟨Z466,Z3639,Z466,Z466⟩,⟨Z1210,Z4104,Z1210,Z1210⟩,(R Z1846 u108 108),Z2655⟩,⟨⟨(R u7 Z701 7),Z3833,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1405,Z2011,(R u120 Z2840 120)⟩,⟨⟨Z886,Z3947,Z886,Z886⟩,Z1532,(R Z2302 u61 61),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3509,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1071 6),Z4047,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1693,(R Z2484 u108 108)⟩,⟨⟨(R u44 Z537 44),Z3703,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R Z1295 u58 58),Z4132,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1880,Z2683⟩,⟨⟨Z746,Z3873,Z746,Z746⟩,Z1434,(R u57 Z2083 57),(R u120 (R Z2907 u118 118) 120)⟩,⟨⟨Z921,Z3973,Z921,Z921⟩,Z1552,Z2345,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,(R Z3980 u76 76),Z929,Z929⟩,Z1563,Z2356⟩,⟨⟨(R u71 Z301 71),Z3517,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),Z4052,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,(R u57 Z2493 57)⟩,⟨⟨Z580,Z3725,Z580,Z580⟩,⟨(R (R Z1318 u89 89) u122 122),Z4138,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1890,Z2688⟩,⟨⟨Z758,Z3878,Z758,Z758⟩,Z1445,(R u44 Z2121 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3375,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z972,Z3998,Z972,Z972⟩,Z1585,Z2378⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3570,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1129 7),Z4071,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1744,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3760,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1373 u123 123),Z4157,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1940 70),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R u1 Z808 1),Z3909,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1492,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3418,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,(R Z4016 u76 76),Z1001,Z1001⟩,Z1621,(R u107 Z2413 107)⟩,⟨⟨Z424,Z3613,Z424,Z424⟩,⟨(R Z1186 u56 56),Z4090,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u107 Z1789 107),Z2627⟩,⟨⟨(R u70 Z674 70),Z3805,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1389,(R u71 Z1988 71),Z2821⟩,⟨⟨Z866,Z3929,Z866,Z866⟩,Z1518,Z2277,Z3211⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3481,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1043,Z4034,Z1043,Z1043⟩,(R u1 Z1647 1),(R Z2459 u64 64)⟩,⟨⟨Z477,Z3651,Z477,Z477⟩,⟨(R u57 Z1229 57),Z4110,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1851 u108 108),Z2663⟩,⟨⟨(R u71 Z720 71),Z3841,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,(R u120 Z2043 120),Z2858⟩,⟨⟨Z896,Z3955,Z896,Z896⟩,Z1538,Z2330,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3325,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z937,Z3984,Z937,Z937⟩,Z1567,Z2360⟩,⟨⟨(R u71 Z309 71),Z3524,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4057,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1721,(R u57 Z2502 57)⟩,⟨⟨Z599,Z3733,Z599,Z599⟩,⟨Z1322,Z4142,Z1322,Z1322⟩,(R Z1903 u69 69),(R u120 Z2692 120)⟩,⟨⟨Z775,Z3882,Z775,Z775⟩,(R Z1453 u61 61),(R u44 Z2130 44),Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3382,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z977,Z4002,Z977,Z977⟩,(R Z1609 u64 64),Z2382⟩,⟨⟨(R u1 Z376 1),Z3577,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1144 71),Z4076,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1749,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3773,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1377,Z4165,Z1377,Z1377⟩,(R Z1952 u118 118),(R u54 Z2761 54)⟩,⟨⟨(R u65 Z824 65),Z3915,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,(R u44 Z2234 44),(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3441,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1013,(R Z4020 u76 76),Z1013,Z1013⟩,Z1627,Z2418⟩,⟨⟨Z437,Z3619,Z437,Z437⟩,⟨Z1194,Z4095,Z1194,Z1194⟩,Z1803,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z682,Z3816,Z682,Z682⟩,Z1393,(R u71 Z1997 71),(R u120 Z2833 120)⟩,⟨⟨Z873,Z3935,Z873,Z873⟩,Z1523,Z2289,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3491,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1056 u69 69),Z4039,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1658 1),Z2469⟩,⟨⟨(R u107 Z513 107),Z3670,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u57 Z1235 57),Z4115,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1863,Z2676⟩,⟨⟨(R u71 Z727 71),Z3860,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1424 u76 76),(R u120 Z2051 120),(R u120 Z2893 120)⟩,⟨⟨Z902,Z3961,Z902,Z902⟩,Z1543,Z2334,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z947,Z3988,Z947,Z947⟩,Z1572,Z2367⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3550,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1113 7),Z4062,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1727,Z2511⟩,⟨⟨Z609,Z3741,Z609,Z609⟩,⟨(R Z1347 u59 59),Z4147,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1912 6),(R u54 Z2701 54)⟩,⟨⟨(R Z790 u76 76),Z3886,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1482,Z2161,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3388,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z984,Z4006,Z984,Z984⟩,(R Z1613 u64 64),Z2390⟩,⟨⟨(R u1 Z385 1),Z3591,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1152 71),Z4081,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1770 u43 43),Z2601⟩,⟨⟨(R u6 Z651 6),Z3780,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1381,(R u7 Z1968 7),(R (R u54 Z2776 54) u56 56)⟩,⟨⟨Z847,Z3921,Z847,Z847⟩,Z1505,(R u44 Z2238 44),(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3454,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),(R Z4025 u76 76),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,(R u107 Z2425 107)⟩,⟨⟨Z453,Z3631,Z453,Z453⟩,⟨(R u120 Z1202 120),Z4100,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1829,Z2649⟩,⟨⟨(R u7 Z695 7),Z3824,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1401,(R u71 Z2003 71),(R u120 Z2837 120)⟩,⟨⟨Z880,(R Z3943 u76 76),Z880,Z880⟩,Z1529,(R Z2299 u61 61),(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3501,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1065 6),Z4043,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),Z2476⟩,⟨⟨Z528,Z3690,Z528,Z528⟩,⟨(R Z1292 u58 58),Z4120,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1874 u5 5),(R u120 Z2680 120)⟩,⟨⟨Z735,Z3864,Z735,Z735⟩,Z1428,(R u57 Z2072 57),(R u120 Z2903 120)⟩,⟨⟨Z913,Z3967,Z913,Z913⟩,Z1547,Z2339,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z952,Z3992,Z952,Z952⟩,Z1581,Z2372⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3564,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1122 7),Z4066,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,(R u54 Z2548 54)⟩,⟨⟨(R Z627 u69 69),Z3756,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1365,Z4152,Z1365,Z1365⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2707 54)⟩,⟨⟨(R u1 Z798 1),(R Z3903 u76 76),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R (R Z2168 u105 105) u122 122),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3412,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z995,Z4012,Z995,Z995⟩,Z1617,(R Z2404 u43 43)⟩,⟨⟨(R u65 Z399 65),Z3596,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1158,Z4085,Z1158,Z1158⟩,Z1778,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3787,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1385,(R u7 Z1976 7),Z2817⟩,⟨⟨Z856,Z3925,Z856,Z856⟩,Z1512,(R u44 Z2242 44),(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3471,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1034,(R Z4030 u76 76),Z1034,Z1034⟩,Z1638,(R u44 Z2436 44)⟩,⟨⟨(R Z468 u76 76),Z3641,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1220 57),Z4105,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1847 u108 108),Z2656⟩,⟨⟨(R u7 Z704 7),Z3835,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1406,Z2013,(R u120 Z2841 120)⟩,⟨⟨Z889,Z3949,Z889,Z889⟩,Z1533,(R u125 Z2305 125),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3510,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4048,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1696,Z2485⟩,⟨⟨(R u44 Z540 44),Z3707,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1307,Z4133,Z1307,Z1307⟩,Z1881,(R u120 Z2684 120)⟩,⟨⟨Z749,Z3874,Z749,Z749⟩,Z1436,(R Z2086 u43 43),(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨Z924,Z3974,Z924,Z924⟩,Z1553,Z2346,(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3320,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z931,Z3981,Z931,Z931⟩,Z1564,Z2357⟩,⟨⟨(R u71 Z302 71),Z3519,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),Z4054,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1715,(R u57 Z2496 57)⟩,⟨⟨Z590,Z3727,Z590,Z590⟩,⟨(R (R Z1319 u89 89) u122 122),Z4139,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1900 u69 69),Z2689⟩,⟨⟨Z760,Z3879,Z760,Z760⟩,(R Z1450 u61 61),Z2124,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3376,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z973,Z3999,Z973,Z973⟩,Z1586,Z2379⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3572,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1130 7),Z4072,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1745,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3762,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4159,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1944 70),(R u54 Z2758 54)⟩,⟨⟨(R u1 Z811 1),Z3910,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨Z141,Z3425,Z141,Z141⟩,⟨Z1002,(R Z4017 u76 76),Z1002,Z1002⟩,Z1622,(R u107 Z2414 107)⟩,⟨⟨Z431,Z3614,Z431,Z431⟩,⟨(R Z1187 u56 56),Z4091,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1795,Z2639⟩,⟨⟨(R u70 Z676 70),Z3806,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,(R u71 Z1991 71),Z2823⟩,⟨⟨Z868,Z3930,Z868,Z868⟩,Z1519,Z2280,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3483,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z4035,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1649 1),Z2463⟩,⟨⟨Z480,Z3652,Z480,Z480⟩,⟨(R u57 Z1231 57),Z4111,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1854,Z2667⟩,⟨⟨(R u71 Z721 71),Z3854,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,(R u120 Z2045 120),(R u120 Z2890 120)⟩,⟨⟨Z897,Z3956,Z897,Z897⟩,Z1539,Z2331,(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3327,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z939,Z3985,Z939,Z939⟩,Z1569,Z2361⟩,⟨⟨(R u71 Z311 71),Z3545,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4058,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,(R u57 Z2503 57)⟩,⟨⟨(R Z601 u5 5),Z3735,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1344 u59 59),Z4144,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1904 u69 69),Z2693⟩,⟨⟨Z781,Z3883,Z781,Z781⟩,(R Z1454 u61 61),(R u44 Z2132 44),(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3384,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z978,Z4003,Z978,Z978⟩,(R Z1610 u64 64),Z2384⟩,⟨⟨(R u1 Z377 1),Z3579,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1146 71),Z4077,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1752,Z2594⟩,⟨⟨(R u6 Z647 6),Z3775,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1378,Z4166,Z1378,Z1378⟩,Z1958,(R u54 Z2762 54)⟩,⟨⟨(R u65 Z830 65),Z3916,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,(R u44 Z2235 44),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3443,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1019,(R Z4021 u76 76),Z1019,Z1019⟩,Z1628,(R u107 Z2419 107)⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨(R u120 Z1196 120),Z4096,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1822,(R Z2645 u123 123)⟩,⟨⟨Z686,Z3817,Z686,Z686⟩,Z1394,(R u71 Z1999 71),(R u120 Z2834 120)⟩,⟨⟨Z875,Z3937,Z875,Z875⟩,Z1525,Z2291,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3495,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z4040,Z1057,Z1057⟩,(R u1 Z1659 1),Z2470⟩,⟨⟨(R u107 Z516 107),Z3680,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1237,Z4116,Z1237,Z1237⟩,Z1864,Z2677⟩,⟨⟨(R u71 Z729 71),Z3861,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1425 u76 76),(R u120 Z2054 120),(R u120 Z2894 120)⟩,⟨⟨Z903,Z3962,Z903,Z903⟩,Z1544,Z2335,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z948,Z3989,Z948,Z948⟩,Z1573,Z2368⟩,⟨⟨Z315,Z3555,Z315,Z315⟩,⟨(R u7 Z1116 7),Z4063,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1730,Z2541⟩,⟨⟨Z612,Z3742,Z612,Z612⟩,⟨(R Z1348 u59 59),Z4148,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1914 6),(R u54 Z2703 54)⟩,⟨⟨(R Z791 u76 76),Z3895,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1484,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3390,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z985,Z4009,Z985,Z985⟩,Z1614,Z2392⟩,⟨⟨(R u1 Z386 1),Z3593,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1153 71),Z4082,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u107 Z1774 107),Z2607⟩,⟨⟨(R u6 Z653 6),Z3783,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1382,(R u7 Z1971 7),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨Z849,Z3922,Z849,Z849⟩,Z1508,(R u44 Z2239 44),Z3158⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3456,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1028 u5 5),(R Z4026 u76 76),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1635,(R u107 Z2427 107)⟩,⟨⟨Z454,Z3632,Z454,Z454⟩,⟨(R u120 Z1204 120),Z4101,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1837,Z2650⟩,⟨⟨(R u7 Z697 7),Z3825,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1402,(R u71 Z2004 71),(R u120 Z2838 120)⟩,⟨⟨Z882,(R Z3944 u76 76),Z882,Z882⟩,Z1530,(R Z2300 u61 61),(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3505,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4045,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u65 Z1679 65),(R Z2482 u108 108)⟩,⟨⟨(R u44 Z531 44),Z3697,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1293 u58 58),Z4121,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1875 u5 5),Z2681⟩,⟨⟨Z739,Z3866,Z739,Z739⟩,Z1430,(R u57 Z2074 57),(R u120 Z2904 120)⟩,⟨⟨Z916,Z3969,Z916,Z916⟩,Z1549,Z2341,(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z3993,Z958,Z958⟩,Z1582,Z2374⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3566,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1124 7),Z4068,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1741,(R u54 Z2554 54)⟩,⟨⟨(R Z628 u69 69),Z3757,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4153,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2710 54)⟩,⟨⟨(R u1 Z802 1),(R Z3904 u76 76),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,(R (R Z2169 u108 108) u122 122),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3413,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z998,Z4013,Z998,Z998⟩,Z1618,(R u107 Z2409 107)⟩,⟨⟨(R u65 Z405 65),Z3602,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1163,Z4087,Z1163,Z1163⟩,(R u107 Z1780 107),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3789,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1386,(R u7 Z1977 7),Z2818⟩,⟨⟨Z858,Z3926,Z858,Z858⟩,Z1513,(R u44 Z2243 44),(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3472,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1035,(R Z4031 u76 76),Z1035,Z1035⟩,Z1639,(R u44 Z2442 44)⟩,⟨⟨(R Z469 u76 76),Z3642,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1223 57),Z4106,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1848,Z2657⟩,⟨⟨(R u7 Z706 7),Z3837,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1408,(R Z2034 u56 56),Z2845⟩,⟨⟨Z892,Z3950,Z892,Z892⟩,Z1534,(R u125 Z2318 125),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3512,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1074 6),Z4049,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,(R Z2486 u108 108)⟩,⟨⟨(R u44 Z542 44),Z3708,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1309,Z4134,Z1309,Z1309⟩,Z1883,(R u120 Z2685 120)⟩,⟨⟨Z751,Z3875,Z751,Z751⟩,Z1439,Z2117,(R u120 (R Z2909 u118 118) 120)⟩,⟨⟨Z925,Z3975,Z925,Z925⟩,Z1555,Z2348,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3321,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z933,Z3982,Z933,Z933⟩,Z1565,Z2358⟩,⟨⟨(R u71 Z303 71),Z3521,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1091 70),Z4055,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1719,(R u57 Z2497 57)⟩,⟨⟨Z592,Z3729,Z592,Z592⟩,⟨(R (R Z1320 u89 89) u122 122),Z4140,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1901 u69 69),(R u120 Z2690 120)⟩,⟨⟨Z761,Z3880,Z761,Z761⟩,(R Z1451 u61 61),Z2126,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3378,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z975,Z4000,Z975,Z975⟩,Z1587,Z2380⟩,⟨⟨(R u1 Z370 1),Z3574,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4074,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3763,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1375,Z4160,Z1375,Z1375⟩,(R u70 Z1946 70),(R u54 Z2759 54)⟩,⟨⟨Z814,Z3911,Z814,Z814⟩,Z1494,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨Z161,Z3434,Z161,Z161⟩,⟨Z1003,(R Z4018 u76 76),Z1003,Z1003⟩,Z1624,(R u107 Z2415 107)⟩,⟨⟨Z433,Z3615,Z433,Z433⟩,⟨Z1191,Z4093,Z1191,Z1191⟩,Z1799,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3808,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1391,(R u71 Z1993 71),Z2824⟩,⟨⟨Z870,Z3933,Z870,Z870⟩,Z1520,Z2283,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3486,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z4036,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),Z2464⟩,⟨⟨(R Z496 u43 43),Z3661,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u57 Z1232 57),Z4112,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1857,(R u120 Z2674 120)⟩,⟨⟨(R u71 Z723 71),Z3858,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1419,Z2048,(R u120 Z2891 120)⟩,⟨⟨Z898,Z3957,Z898,Z898⟩,Z1540,Z2332,Z3300⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3328,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z942,Z3986,Z942,Z942⟩,Z1570,Z2362⟩,⟨⟨(R u71 Z312 71),Z3546,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1105 u118 118),Z4060,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1724,(R u57 Z2505 57)⟩,⟨⟨(R Z602 u5 5),Z3737,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1345 u59 59),Z4145,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1905,Z2697⟩,⟨⟨(R Z786 u76 76),Z3884,(R Z786 u76 76),(R Z786 u76 76)⟩,(R Z1475 u89 89),Z2135,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3385,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z981,Z4004,Z981,Z981⟩,(R Z1611 u64 64),Z2385⟩,⟨⟨(R u1 Z379 1),Z3582,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4078,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1758,Z2595⟩,⟨⟨(R u6 Z648 6),Z3776,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1379,Z4167,Z1379,Z1379⟩,(R u7 Z1962 7),(R u54 Z2770 54)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3917,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1500,(R u44 Z2236 44),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3445,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,(R Z4023 u76 76),Z1022,Z1022⟩,Z1629,(R u107 Z2420 107)⟩,⟨⟨Z443,Z3625,Z443,Z443⟩,⟨(R u120 Z1198 120),Z4097,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1826,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3820,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1395,(R u71 Z2000 71),(R u120 Z2835 120)⟩,⟨⟨Z876,Z3940,Z876,Z876⟩,Z1526,Z2294,(R u125 Z3239 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3498,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1060 6),Z4041,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1661,Z2471⟩,⟨⟨(R u107 Z519 107),Z3686,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1269,Z4117,Z1269,Z1269⟩,Z1866,(R u120 Z2678 120)⟩,⟨⟨(R u71 Z730 71),Z3862,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1426 u76 76),Z2059,(R u120 Z2895 120)⟩,⟨⟨Z905,Z3963,Z905,Z905⟩,Z1545,Z2336,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z3990,Z950,Z950⟩,Z1578,Z2369⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3559,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1118 7),Z4064,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,(R u54 Z2542 54)⟩,⟨⟨Z618,Z3746,Z618,Z618⟩,⟨Z1354,Z4150,Z1354,Z1354⟩,(R u54 (R u6 Z1915 6) 54),(R u54 Z2704 54)⟩,⟨⟨Z792,Z3900,Z792,Z792⟩,Z1485,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3408,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,Z4010,Z986,Z986⟩,Z1615,Z2396⟩,⟨⟨Z391,Z3594,Z391,Z391⟩,⟨(R u71 Z1155 71),Z4083,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1775,(R Z2615 u59 59)⟩,⟨⟨Z656,Z3784,Z656,Z656⟩,Z1383,(R u7 Z1973 7),(R (R u54 Z2779 54) u56 56)⟩,⟨⟨Z850,Z3923,Z850,Z850⟩,Z1509,(R u44 Z2240 44),(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3458,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1031,(R Z4027 u76 76),Z1031,Z1031⟩,Z1636,Z2432⟩,⟨⟨Z457,Z3635,Z457,Z457⟩,⟨(R u120 Z1207 120),Z4102,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1838,Z2651⟩,⟨⟨(R u7 Z700 7),Z3830,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1403,Z2005,(R u120 Z2839 120)⟩,⟨⟨Z884,Z3945,Z884,Z884⟩,Z1531,(R Z2301 u61 61),(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3508,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1069 6),Z4046,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1687 u105 105) u113 113),(R Z2483 u108 108)⟩,⟨⟨(R u44 Z534 44),Z3701,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R Z1294 u58 58),Z4122,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1879,Z2682⟩,⟨⟨Z745,Z3868,Z745,Z745⟩,Z1431,(R u57 Z2081 57),(R u120 (R Z2906 u118 118) 120)⟩,⟨⟨Z919,Z3970,Z919,Z919⟩,Z1550,Z2343,(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z960,Z3994,Z960,Z960⟩,Z1583,Z2376⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3568,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1126 7),Z4069,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1742,(R Z2565 u58 58)⟩,⟨⟨(R Z630 u69 69),Z3758,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4155,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1935 70),Z2713⟩,⟨⟨(R u1 Z804 1),Z3905,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R u107 Z2214 107),(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3415,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,Z4014,Z999,Z999⟩,Z1619,Z2410⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3610,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1168,Z4088,Z1168,Z1168⟩,(R u107 Z1783 107),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3792,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1387,(R u7 Z1978 7),Z2819⟩,⟨⟨Z860,Z3927,Z860,Z860⟩,Z1516,(R u44 (R Z2245 u43 43) 44),(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3477,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1037,Z4032,Z1037,Z1037⟩,Z1640,(R u44 Z2446 44)⟩,⟨⟨(R Z471 u76 76),Z3644,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u57 Z1225 57),Z4107,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1849 u108 108),Z2661⟩,⟨⟨(R u71 Z714 71),Z3839,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1410,Z2039,Z2849⟩,⟨⟨Z894,Z3951,Z894,Z894⟩,Z1535,(R Z2324 u105 105),Z3296⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3514,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4050,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1705,(R Z2487 u108 108)⟩,⟨⟨(R u44 Z543 44),Z3710,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1312,Z4135,Z1312,Z1312⟩,Z1884,(R u120 Z2686 120)⟩,⟨⟨Z752,Z3876,Z752,Z752⟩,Z1440,(R u44 Z2118 44),(R u120 Z2910 120)⟩,⟨⟨Z926,Z3977,Z926,Z926⟩,Z1561,Z2351,Z3317⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456250 ok2456250)
